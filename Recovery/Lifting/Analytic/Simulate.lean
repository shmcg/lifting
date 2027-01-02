import Lifting.Analytic.BitCost

/-! Simulate each query by any deterministic common-output protocol for
the single gadget. Prefixes disjoint from the charged fiber cost nothing. -/
noncomputable section
namespace Pointwise
open Balanced (Word)
open Arbitrary Real Finset
open scoped BigOperators Classical
variable {n k : ℕ} {X Y A : Type}

inductive Computes (X Y : Type) : (X → Y → Bool) → ℕ → Prop where
  | stop (b : Bool) (k : ℕ) : Computes X Y (fun _ _ => b) k
  | node (r : X → Y → Bool) (hl : Local r) (f : Bool → X → Y → Bool)
      {k : ℕ} (h : ∀ b, Computes X Y (f b) k) :
      Computes X Y (fun x y => f (r x y) x y) (k+1)

lemma Computes.at {f : X → Y → Bool} (h : Computes X Y f k) (i : Fin n) :
    Computes (Fin n → X) (Fin n → Y) (fun x y => f (x i) (y i)) k := by
  induction h with
  | stop b k => exact .stop b k
  | node r hl f h ih =>
    refine .node (X := Fin n → X) (Y := Fin n → Y) (fun x y => r (x i) (y i)) ?_ (fun b x y => f b (x i) (y i)) ih
    rcases hl with ⟨a,ha⟩|⟨a,ha⟩
    · exact .inl ⟨fun x => a (x i),fun _ _ => ha _ _⟩
    · exact .inr ⟨fun y => a (y i),fun _ _ => ha _ _⟩

variable [Fintype X] [Fintype Y] {G : Gadget X Y} {z : Word n}

def CanRun (G : Gadget X Y) (z : Word n) (P : A → Mat X Y n) (t : ℝ) :=
  ∀ (M : Mat X Y n), (∀ x y, 0 ≤ M x y) →
    ∃ c, Runs G z A M P c ∧ c ≤ internal G z M + t * profile G M z

/-- The bit at the end of the single-coordinate protocol selects the continuation. -/
lemma with_bit {f : (Fin n → X) → (Fin n → Y) → Bool}
    (h : Computes _ _ f k) (b₀ : Bool) (P : Bool → A → Mat X Y n) (t : Bool → ℝ)
    (H : ∀ b, CanRun G z (P b) (t b)) (M : Mat X Y n) (hm : ∀ x y, 0 ≤ M x y)
    (hf : ∀ x y, (x,y) ∈ fiber G z → M x y ≠ 0 → f x y = b₀) :
    ∃ c, Runs G z A M (fun a x y => P (f x y) a x y) c ∧
      c ≤ internal G z M + (k * log 2 + t b₀) * profile G M z := by
  induction h generalizing M with
  | stop b k =>
    obtain ⟨c,hc,hb⟩ := H b M hm
    refine ⟨c,hc,hb.trans ?_⟩
    by_cases e : b = b₀
    · rw [e]
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (log_pos (by norm_num : (1:ℝ)<2)).le))
        (mass_nn G z hm)) _
    · have hz : profile G M z = 0 := by
        rw [profile_eq_fiber]
        apply expect_eq_zero
        exact fun p hp => by_contra fun h' => e (hf p.1 p.2 hp h')
      simp [hz]
  | @node r hl f k h ih =>
    let a : Mat X Y n := fun x y => if r x y then 1 else 0
    have ha : Local a := by
      rcases hl with ⟨u,h⟩|⟨v,h⟩
      · exact .inl ⟨fun x => if u x then 1 else 0,fun x y => by simp [a,h]⟩
      · exact .inr ⟨fun y => if v y then 1 else 0,fun x y => by simp [a,h]⟩
    have ha' (x y) : 0 ≤ a x y ∧ a x y ≤ 1 := by unfold a; split <;> norm_num
    let U : Mat X Y n := fun x y => M x y * a x y
    let V : Mat X Y n := fun x y => M x y * (1-a x y)
    have hu (x y) : 0 ≤ U x y := mul_nonneg (hm x y) (ha' x y).1
    have hv (x y) : 0 ≤ V x y := mul_nonneg (hm x y) (sub_nonneg.mpr (ha' x y).2)
    have e (x y) : M x y = U x y + V x y := by unfold U V; ring
    have dis : (∀ x, (∀ y, U x y = 0) ∨ (∀ y, V x y = 0)) ∨
        (∀ y, (∀ x, U x y = 0) ∨ (∀ x, V x y = 0)) := by
      rcases hl with ⟨u,g⟩|⟨v,g⟩
      · left; intro x; cases hx : u x <;> simp [U,V,a,g,hx]
      · right; intro y; cases hy : v y <;> simp [U,V,a,g,hy]
    obtain ⟨c,hc,ec⟩ := ih true U hu (by
      intro x y hx hne
      cases hxy : r x y with
      | false => simp [U,a,hxy] at hne
      | true => simpa [hxy] using hf x y hx (left_ne_zero_of_mul hne))
    obtain ⟨d,hd,ed⟩ := ih false V hv (by
      intro x y hx hne
      cases hxy : r x y with
      | true => simp [V,a,hxy] at hne
      | false => simpa [hxy] using hf x y hx (left_ne_zero_of_mul hne))
    refine ⟨c+d,?_,?_⟩
    · convert Runs.send M a ha ha' hc hd using 1
      funext j x y
      cases hxy : r x y <;> simp [a,hxy]
    · have hc' := split_cost G z hu hv e dis
      rw [split_mass G z e] at hc' ⊢
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [ec,ed,hc']

def out (G : Gadget X Y) (x : Fin n → X) (y : Fin n → Y) : Word n :=
  fun i => G.g (x i) (y i)

theorem Reads.simulate {F : Word n → A → ℝ} {q : ℝ} (h : Reads z A F q)
    (hb : Computes X Y G.g k) :
    CanRun G z (fun a x y => F (out G x y) a) (k * log 2 * q) := by
  induction h with
  | leaf a =>
    intro M _
    exact ⟨_,.leaf M a,by simp⟩
  | ask i F q h ih =>
    intro M hm
    obtain ⟨c,hc,he⟩ := with_bit (hb.at i) (z i)
      (fun b a x y => F b (out G x y) a) (fun b => k * log 2 * q b) ih M hm
      (fun _ _ hp _ => (mem_filter.mp hp).2 i)
    exact ⟨c,hc,by rw [mul_add,mul_one]; exact he⟩
  | draw p hp hs F q h ih =>
    intro M hm
    choose c hc he using fun i => ih i M hm
    refine ⟨_,Runs.publicCoin M p hp hs (fun i a x y => F i (out G x y) a) c hc,?_⟩
    refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (hp i)) ?_
    simp only [mul_add,sum_add_distrib,← sum_mul,hs,one_mul]
    apply le_of_eq
    congr 1
    simp only [mul_sum,sum_mul]
    exact sum_congr rfl fun i _ => by ring

end Pointwise
