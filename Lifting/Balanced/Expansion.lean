module

public import Lifting.Balanced.PositiveStep
public import Lifting.Balanced.Signed

@[expose] public section

/-! Tensorization of the two separate literal budgets. The subcubes are
chosen once, ahead of all output words and all width cutoffs. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Balanced.Positive

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

abbrev Pattern (n : ℕ) := Fin n → Option Bool

def width (s : Pattern n) : ℕ := ∑ i, width1 (s i)
def cube (s : Pattern n) (z : Word n) : ℝ := ∏ i, lit (s i) (z i)

structure Expansion (γ C : ℝ) (f : Word n → ℝ) where
  I : Type
  fin : Fintype I
  s : I → Pattern n
  c : I → ℝ
  nn : ∀ i, 0 ≤ c i
  eq : ∀ z, letI := fin
            f z = ∑ i, c i * cube (s i) z
  price : ∀ z, letI := fin
               ∑ i, γ ^ width (s i) * (c i * cube (s i) z) ≤ C

lemma cube_cons (t : Option Bool) (s : Pattern n) (b : Bool) (z : Word n) :
    cube (Fin.cons t s) (Fin.cons b z) = lit t b * cube s z := by
  simp [cube, Fin.prod_univ_succ]

lemma width_cons (t : Option Bool) (s : Pattern n) :
    width (Fin.cons t s) = width1 t + width s := by
  simp [width, Fin.sum_univ_succ]

lemma cons_norm (p : ℝ) (u : (Fin (n+1) → X) → ℝ) :
    normp p u = whole p (fun (x : Fin n → X) i => u (Fin.cons i x)) := by
  unfold normp whole
  rw [Signed.mean_cons]

lemma zero_norm {p : ℝ} (hp : 1 < p) (u : (Fin 0 → X) → ℝ) (hu : ∀ x, 0 ≤ u x)
    (x : Fin 0 → X) : normp p u = u x := by
  unfold normp
  simp only [show (fun y => |u y| ^ p) = (fun _ => |u x| ^ p) from
    funext fun y => by rw [Subsingleton.elim y x], Fintype.expect_const]
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel (by linarith : p ≠ 0),
    Real.rpow_one, abs_of_nonneg (hu x)]

lemma profile_sum (G : Gadget X Y) {I : Type} [Fintype I]
    (c : I → ℝ) (A : I → (Fin n → X) → ℝ) (B : I → (Fin n → Y) → ℝ) (z : Word n) :
    profile G (fun x y => ∑ j, c j * (A j x * B j y)) z =
     ∑ j, c j * profile G (fun x y => A j x * B j y) z := by
  simp only [profile, sum_mul, expect_sum_comm, mul_expect, mul_assoc]

/-- A side budget can depend on the word length. The induction needs only
its value on the empty word and a split that pays for the two suffixes. -/
abbrev SideCost (X : Type) := ∀ n : ℕ, ((Fin n → X) → ℝ) → ℝ

structure WordSplit (G : Gadget X Y) (γ : ℝ) (N : SideCost X) (M : SideCost Y)
    (u : (Fin (n+1) → X) → ℝ) (v : (Fin (n+1) → Y) → ℝ) where
  I : Type
  fin : Fintype I
  a : I → Option Bool
  w : I → ℝ
  p : I → (Fin n → X) → ℝ
  q : I → (Fin n → Y) → ℝ
  hw : ∀ j, 0 ≤ w j
  hp : ∀ j x, 0 ≤ p j x
  hq : ∀ j y, 0 ≤ q j y
  eq : ∀ b x y, letI := fin
        (𝔼 i, 𝔼 k, u (Fin.cons i x) * v (Fin.cons k y) * (1 + sgn b * G.g i k)) =
          ∑ j, (w j * lit (a j) b) * (p j x * q j y)
  cost : ∀ b, letI := fin
        ∑ j, (γ ^ width1 (a j) * (w j * lit (a j) b)) * (N n (p j) * M n (q j))
            ≤ N (n+1) u * M (n+1) v

def WordStep (G : Gadget X Y) (γ : ℝ) (N : SideCost X) (M : SideCost Y) : Prop :=
  ∀ n (u : (Fin (n+1) → X) → ℝ) (v : (Fin (n+1) → Y) → ℝ),
    (∀ x, 0 ≤ u x) → (∀ y, 0 ≤ v y) → Nonempty (WordSplit G γ N M u v)

/-- For either density convention, remove a coordinate,
apply its literal split, and average the remaining coordinates. -/
def densityProfile (ρ : Bool → X → Y → ℝ)
    (M : (Fin n → X) → (Fin n → Y) → ℝ) (z : Word n) :=
  𝔼 x, 𝔼 y, M x y * ∏ i, ρ (z i) (x i) (y i)

abbrev PrefixSplit (ρ : Bool → X → Y → ℝ) (γ : ℝ) (N : SideCost X) (M : SideCost Y)
    (u : (Fin (n+1) → X) → ℝ) (v : (Fin (n+1) → Y) → ℝ) :=
  LiteralSplit γ (N n) (M n)
    (fun b x y => 𝔼 i, 𝔼 k, u (Fin.cons i x) * v (Fin.cons k y) * ρ b i k)
    (N (n+1) u * M (n+1) v)

def PrefixStep (ρ : Bool → X → Y → ℝ) (γ : ℝ) (N : SideCost X) (M : SideCost Y) : Prop :=
  ∀ n (u : (Fin (n+1) → X) → ℝ) (v : (Fin (n+1) → Y) → ℝ),
    (∀ x, 0 ≤ u x) → (∀ y, 0 ≤ v y) → Nonempty (PrefixSplit ρ γ N M u v)

lemma split_profile {ρ : Bool → X → Y → ℝ} {γ : ℝ} {N : SideCost X} {M : SideCost Y}
    {u : (Fin (n+1) → X) → ℝ} {v : (Fin (n+1) → Y) → ℝ}
    (D : PrefixSplit ρ γ N M u v) (b : Bool) (t : Word n) :
    letI := D.fin
    densityProfile ρ (fun x y => u x * v y) (Fin.cons b t) =
      ∑ j, (D.w j * lit (D.a j) b) * densityProfile ρ (fun x y => D.A j x * D.B j y) t := by
  unfold densityProfile
  rw [Signed.mean_cons (n := n)]
  simp_rw [Signed.mean_cons (n := n)]
  have he (x : Fin n → X) (y : Fin n → Y) := D.eq b x y
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_assoc]
  have hcomm (f : X → (Fin n → Y) → ℝ) :
      (𝔼 i, 𝔼 y, f i y) = 𝔼 y, 𝔼 i, f i y := expect_comm _ _ _
  simp_rw [hcomm]
  simp_rw [← expect_mul, he]
  simp only [sum_mul, expect_sum_comm, mul_expect, mul_assoc]

lemma tensorize_density {ρ : Bool → X → Y → ℝ} {γ : ℝ} {N : SideCost X} {M : SideCost Y}
    (hg : 0 ≤ γ)
    (baseX : ∀ u, (∀ x, 0 ≤ u x) → ∀ x, N 0 u = u x)
    (baseY : ∀ v, (∀ y, 0 ≤ v y) → ∀ y, M 0 v = v y)
    (st : PrefixStep ρ γ N M)
    (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    Nonempty (Expansion γ (N n u * M n v) (densityProfile ρ (fun x y => u x * v y))) := by
  induction n with
  | zero =>
    let x₀ : Fin 0 → X := default
    let y₀ : Fin 0 → Y := default
    rw [baseX u hu x₀, baseY v hv y₀]
    refine ⟨⟨Unit, inferInstance, fun _ => Fin.elim0, fun _ => u x₀ * v y₀,
      fun _ => mul_nonneg (hu _) (hv _), ?_, ?_⟩⟩
    · intro z
      simp [densityProfile, cube, x₀, y₀]
    · intro z
      simp [width, cube]
  | succ n ih =>
    obtain ⟨S⟩ := st n u v hu hv
    let := S.fin
    let E := fun i => Classical.choice (ih (S.A i) (S.B i) (S.hA i) (S.hB i))
    let : ∀ i : S.I, Fintype (E i).I := fun i => (E i).fin
    refine ⟨⟨(Σ i : S.I, (E i).I), inferInstance,
      fun j => Fin.cons (S.a j.1) ((E j.1).s j.2),
      fun j => S.w j.1 * (E j.1).c j.2, fun j => mul_nonneg (S.hw _) ((E j.1).nn _),
      ?_, ?_⟩⟩
    · intro z
      obtain ⟨⟨b,t⟩,rfl⟩ := (Fin.consEquiv fun _ : Fin (n+1) => Bool).surjective z
      change densityProfile ρ _ (Fin.cons b t) = _
      rw [split_profile S, Fintype.sum_sigma]
      apply sum_congr rfl
      intro i _
      rw [(E i).eq, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      change _ = _ * cube _ (Fin.cons b t)
      rw [cube_cons]
      ring
    · intro z
      obtain ⟨⟨b,t⟩,rfl⟩ := (Fin.consEquiv fun _ : Fin (n+1) => Bool).surjective z
      rw [Fintype.sum_sigma]
      refine le_trans ?_ (S.cost b)
      apply sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_left ((E i).price t)
        (mul_nonneg (pow_nonneg hg (width1 (S.a i)))
          (mul_nonneg (S.hw i) (lit_nn (S.a i) b)))
      refine le_trans (le_of_eq ?_) h
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      change _ * (_ * cube _ (Fin.cons b t)) = _
      rw [cube_cons, width_cons, pow_add]
      ring

lemma prefix_step {G : Gadget X Y} {γ : ℝ} {N : SideCost X} {M : SideCost Y}
    (st : WordStep G γ N M) : PrefixStep (fun b i k => 1 + sgn b * G.g i k) γ N M := by
  intro n u v hu hv
  obtain ⟨S⟩ := st n u v hu hv
  exact ⟨⟨S.I,S.fin,S.a,S.w,S.p,S.q,S.hw,S.hp,S.hq,S.eq,S.cost⟩⟩

lemma tensorize {G : Gadget X Y} {γ : ℝ} {N : SideCost X} {M : SideCost Y}
    (hg : 0 ≤ γ)
    (baseX : ∀ u, (∀ x, 0 ≤ u x) → ∀ x, N 0 u = u x)
    (baseY : ∀ v, (∀ y, 0 ≤ v y) → ∀ y, M 0 v = v y)
    (st : WordStep G γ N M)
    (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    Nonempty (Expansion γ (N n u * M n v) (profile G (fun x y => u x * v y))) :=
  tensorize_density hg baseX baseY (prefix_step st) u v hu hv

/-- Specialize the finite-space inequality to the two spaces of suffix words. -/
lemma word_step [Nonempty X] [Nonempty Y] {G : Gadget X Y} {γ p : ℝ} (st : Step G γ p) :
    WordStep G γ (fun _ => normp p) (fun _ => normp p) := by
  intro n u v hu hv
  obtain ⟨S⟩ := st (fun (x : Fin n → X) i => u (Fin.cons i x))
    (fun (y : Fin n → Y) j => v (Fin.cons j y)) (fun _ _ => hu _) (fun _ _ => hv _)
  refine ⟨⟨S.I, S.fin, S.a, S.w, S.A, S.B, S.hw, S.hA, S.hB, S.eq, ?_⟩⟩
  intro b
  rw [cons_norm p u, cons_norm p v]
  exact S.cost b

lemma expansion [Nonempty X] [Nonempty Y] {G : Gadget X Y} {p γ : ℝ}
    (hp : 1 < p) (hg : 1 < γ) (st : Step G γ p)
    (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    Nonempty (Expansion γ (normp p u * normp p v) (profile G (fun x y => u x * v y))) :=
  tensorize (zero_lt_one.trans hg).le (zero_norm hp) (zero_norm hp) (word_step st) u v hu hv

end Balanced.Positive
