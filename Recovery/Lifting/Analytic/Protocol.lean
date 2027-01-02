import Lifting.Analytic.ExactSampler

/-! Finite two-party protocols in behavioral form. At a message node the
probability of a one depends on the sender's input and the public history.
A public coin branches independently of the inputs. At a leaf the answer
is fixed, so one can label leaves by entire public histories as well.

M is the likelihood of the private transcript prefix, conditional on public
coins. The output law P is conditional on reaching this node. The information
index is in nats: sum the transcript contributions at leaves and average
over public coins. For a regular channel the two marginals of the fiber are
uniform, so the three x log x terms in 'internal' are exactly the expansion
of I(X;T|Y,R) + I(Y;T|X,R). -/
noncomputable section
namespace Pointwise
open Balanced (Word)
open Balanced.Positive Arbitrary Real Finset
open scoped BigOperators Classical
variable {n : ℕ} {X Y A : Type} [Fintype X] [Fintype Y]

abbrev Mat (X Y : Type) (n : ℕ) := (Fin n → X) → (Fin n → Y) → ℝ

def Local {U V T : Type} (r : U → V → T) : Prop :=
  (∃ a : U → T, ∀ x y, r x y = a x) ∨ (∃ b : V → T, ∀ x y, r x y = b y)

inductive Runs (G : Gadget X Y) (z : Word n) (A : Type) :
    Mat X Y n → (A → Mat X Y n) → ℝ → Prop where
  | leaf (M : Mat X Y n) (a : A) :
      Runs G z A M (fun b _ _ => atom a b) (internal G z M)
  | send (M r : Mat X Y n) (hl : Local r) (hr : ∀ x y, 0 ≤ r x y ∧ r x y ≤ 1)
      {P Q : A → Mat X Y n} {c d : ℝ}
      (yes : Runs G z A (fun x y => M x y * r x y) P c)
      (no : Runs G z A (fun x y => M x y * (1 - r x y)) Q d) :
      Runs G z A M (fun a x y => r x y * P a x y + (1-r x y) * Q a x y) (c+d)
  | publicCoin (M : Mat X Y n) {I : Type} [Fintype I] (p : I → ℝ)
      (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
      (P : I → A → Mat X Y n) (c : I → ℝ) (h : ∀ i, Runs G z A M (P i) (c i)) :
      Runs G z A M (fun a x y => ∑ i, p i * P i a x y) (∑ i, p i * c i)

variable {G : Gadget X Y} {z : Word n} {M : Mat X Y n} {P : A → Mat X Y n} {c : ℝ}

lemma Runs.total [Fintype A] (h : Runs G z A M P c) (x y) : ∑ a, P a x y = 1 := by
  induction h with
  | leaf => simp [atom]
  | send M r hl hr yes no iy ino =>
    rw [sum_add_distrib,← mul_sum,← mul_sum,iy,ino]; ring
  | publicCoin M p hp hs P c h ih =>
    rw [sum_comm]
    simp_rw [← mul_sum,ih,mul_one,hs]

def Product (M : Mat X Y n) : Prop :=
  ∃ (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ), (∀ x, 0 ≤ u x) ∧ (∀ y, 0 ≤ v y) ∧ M = fun x y => u x * v y

omit [Fintype X] [Fintype Y] in
lemma Product.branch {r : Mat X Y n} (h : Product M) (hl : Local r)
    (hr : ∀ x y, 0 ≤ r x y) (hx : Nonempty X) (hy : Nonempty Y) :
    Product (fun x y => M x y * r x y) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  rcases hl with ⟨a,ha⟩|⟨a,ha⟩
  · refine ⟨fun x => u x * a x, v, fun x => mul_nonneg (hu x) ?_, hv, ?_⟩
    · rw [← ha x (fun _ => hy.some)]; exact hr _ _
    · funext x y; rw [ha]; ring
  · refine ⟨u,fun y => v y * a y, hu, fun y => mul_nonneg (hv y) ?_, ?_⟩
    · rw [← ha (fun _ => hx.some) y]; exact hr _ _
    · funext x y; rw [ha]; ring

omit [Fintype X] [Fintype Y] in
lemma Local.compl {r : Mat X Y n} (h : Local r) : Local (fun x y => 1 - r x y) := by
  rcases h with ⟨a,ha⟩|⟨a,ha⟩
  · exact .inl ⟨fun x => 1 - a x, fun x y => by simp only [ha]⟩
  · exact .inr ⟨fun y => 1 - a y, fun x y => by simp only [ha]⟩

def Aggregate [Fintype A] (G : Gadget X Y) (z : Word n) (γ : ℝ)
    (M : Mat X Y n) (P : A → Mat X Y n) (c : ℝ) : Prop :=
  ∃ d : A → Pattern n → ℝ, (∀ a s, 0 ≤ d a s) ∧
    (∀ w a, profile G (fun x y => M x y * P a x y) w = ∑ s, d a s * cube s w) ∧
    2 * log γ * meanReads d z ≤ c

variable [Fintype A] {γ : ℝ}

theorem Runs.expansion (h : Runs G z A M P c) (hw : HasMeanWidth G γ)
    (hm : Product M) : Aggregate G z γ M P c := by
  obtain ⟨x₀,y₀,_⟩ := G.onto false
  induction h with
  | leaf M a =>
    obtain ⟨u,v,hu,hv,rfl⟩ := hm
    obtain ⟨d,hd,he,hp⟩ := hw z u v hu hv
    refine ⟨fun b s => if b = a then d s else 0,fun b s => ?_,fun w b => ?_,?_⟩
    · dsimp only; split; exact hd _; exact le_rfl
    · by_cases e : a = b
      · subst b; simpa [atom] using he w
      · simp [atom,e,Ne.symm e,profile]
    · unfold meanReads
      rw [sum_eq_single_of_mem a (mem_univ _)]
      · simpa using hp
      · intro b _ hb; simp [hb]
  | send M r hl hr yes no iy ino =>
    obtain ⟨e,he,eh,ec⟩ := iy (hm.branch hl (fun x y => (hr x y).1) ⟨x₀⟩ ⟨y₀⟩)
    obtain ⟨f,hf,fh,fc⟩ := ino (hm.branch hl.compl
      (fun x y => sub_nonneg.mpr (hr x y).2) ⟨x₀⟩ ⟨y₀⟩)
    refine ⟨fun a s => e a s + f a s,fun a s => add_nonneg (he a s) (hf a s),?_,?_⟩
    · intro w a
      simp only [add_mul,sum_add_distrib,← eh,← fh]
      simp only [profile,mul_add,add_mul,expect_add_distrib,mul_assoc]
    · simpa only [meanReads,add_mul,mul_add,sum_add_distrib] using add_le_add ec fc
  | publicCoin M p hp hs F c h ih =>
    choose d hd he hc using fun i => ih i hm
    refine ⟨fun a s => ∑ i, p i * d i a s,
      fun a s => sum_nonneg fun i _ => mul_nonneg (hp i) (hd i a s),?_,?_⟩
    · intro w a
      simp only [sum_mul]
      rw [sum_comm]
      simp_rw [mul_assoc,← mul_sum,← he]
      simp only [profile,mul_sum,sum_mul,expect_sum_comm,mul_expect,mul_assoc]
      refine sum_congr rfl fun i _ => expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
      ring
    · refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (hp i))
      simp only [meanReads,sum_mul,mul_sum]
      rw [show (∑ a, ∑ s, ∑ i, 2 * log γ * (width s * (p i * d i a s * cube s z))) =
        ∑ a, ∑ i, ∑ s, 2 * log γ * (width s * (p i * d i a s * cube s z)) by
          apply sum_congr rfl; intro a _; rw [sum_comm]]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => sum_congr rfl fun s _ => ?_
      ring

/-- The labels may name the full transcript including all public coins. -/
theorem transcript_sampler (h : Runs G z A (fun _ _ => 1) P c)
    (hw : HasMeanWidth G γ) :
    ∃ q, Reads z A (fun w a => profile G (P a) w) q ∧ 2 * log γ * q ≤ c := by
  obtain ⟨d,hd,he,hc⟩ := h.expansion hw
    ⟨fun _ => 1,fun _ => 1,fun _ => zero_le_one,fun _ => zero_le_one,by simp⟩
  refine ⟨_,exact_sampler z _ d hd (by simpa using he) (fun w => ?_),hc⟩
  simp only [profile,← expect_sum_comm,← sum_mul,h.total,one_mul]
  simpa only [profile,one_mul] using profile_one G w

end Pointwise
