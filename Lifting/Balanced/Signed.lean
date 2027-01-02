module

public import Lifting.Balanced.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Weighted Fourier recovery for arbitrary balanced gadgets

A single-coordinate split suffices. Its free part pairs the means of the two
factors. Its active part pairs the centered first factor with the image of the
second under the scaled gadget. Both maps are contractions into direct sums.
-/

noncomputable section

namespace Balanced
open Finset
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

def weightedMass (l : ℝ) (f : Word n → ℝ) : ℝ :=
  ∑ s : Finset (Fin n), l ^ s.card * |fourier f s|

namespace Signed

/-- Uniform expectation of a product of separate one-letter functions. -/
theorem tensorMean (f : Fin n → X → ℝ) :
    (𝔼 x : Fin n → X, ∏ i, f i (x i)) = ∏ i, 𝔼 a, f i a := by
  classical
  simp only [Fintype.expect_eq_sum_div_card, ← Fintype.prod_sum f, prod_div_distrib,
    prod_const, card_univ, Fintype.card_fin, Fintype.card_fun, Nat.cast_pow]

lemma fourier_profile (G : Gadget X Y)
    (M : (Fin n → X) → (Fin n → Y) → ℝ) (s : Finset (Fin n)) :
    fourier (profile G M) s =
      𝔼 x, 𝔼 y, M x y * ∏ i ∈ s, G.g (x i) (y i) := by
  unfold fourier profile
  simp_rw [expect_mul]
  rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  simp only [mul_assoc, ← mul_expect]
  congr 1
  let f := fun (i : Fin n) (b : Bool) =>
    (1 + sgn b * G.g (x i) (y i)) * (if i ∈ s then sgn b else 1)
  have he (i : Fin n) : (𝔼 b, f i b) = if i ∈ s then G.g (x i) (y i) else 1 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
    by_cases hi : i ∈ s <;> simp [f, hi, sgn] ; ring
  have hp (z : Word n) : chi s z = ∏ i, (if i ∈ s then sgn (z i) else 1) := by
    rw [chi, ← prod_filter]
    simp
  simp only [hp, ← prod_mul_distrib]
  change (𝔼 z : Word n, ∏ i, f i (z i)) = _
  rw [tensorMean]
  simp_rw [he]
  rw [← prod_filter]
  simp

/-- Index subsets of coordinates by their Boolean indicator words. -/
def mask (n : ℕ) : Word n ≃ Finset (Fin n) where
  toFun s := univ.filter fun i => s i
  invFun t i := decide (i ∈ t)
  left_inv s := by funext i; simp
  right_inv t := by ext i; simp

private def atom (G : Gadget X Y) (l : ℝ) (t : Bool) (a : X) (b : Y) : ℝ :=
  if t then l * G.g a b else 1

private def coeff (G : Gadget X Y) (l : ℝ) (s : Word n)
    (M : (Fin n → X) → (Fin n → Y) → ℝ) : ℝ :=
  𝔼 x, 𝔼 y, M x y * ∏ i, atom G l (s i) (x i) (y i)

private def cost (G : Gadget X Y) (l : ℝ)
    (M : (Fin n → X) → (Fin n → Y) → ℝ) : ℝ := ∑ s, |coeff G l s M|

private lemma mass_eq (G : Gadget X Y) {l : ℝ} (hl : 0 ≤ l)
    (M : (Fin n → X) → (Fin n → Y) → ℝ) :
    weightedMass l (profile G M) = cost G l M := by
  unfold weightedMass
  rw [← (mask n).sum_comp]
  refine sum_congr rfl fun s _ => ?_
  have hp (x : Fin n → X) (y : Fin n → Y) :
      (∏ i, atom G l (s i) (x i) (y i)) =
        l ^ (mask n s).card * ∏ i ∈ mask n s, G.g (x i) (y i) := by
    rw [← prod_const, ← prod_mul_distrib]
    simp [mask, prod_filter, atom]
  rw [fourier_profile, ← abs_of_nonneg (pow_nonneg hl (mask n s).card), ← abs_mul]
  simp only [coeff, hp, mul_expect]
  congr 1
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
  ring

private def headAt {Z : Type} (f : (Fin (n+1) → Z) → ℝ) (z : Fin n → Z) (a : Z) : ℝ :=
  f (Fin.cons a z)

lemma mean_cons {Z : Type} [Fintype Z] (f : (Fin (n+1) → Z) → ℝ) :
    (𝔼 x, f x) = 𝔼 x : Fin n → Z, 𝔼 a, f (Fin.cons a x) := by
  rw [expect_comm, ← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv fun _ => Z) _ _ (fun _ => rfl)).symm

/-- Split off the first output coordinate before averaging the remaining gadget copies. -/
lemma profile_cons (G : Gadget X Y)
    (M : (Fin (n+1) → X) → (Fin (n+1) → Y) → ℝ) (b : Bool) (z : Word n) :
    profile G M (Fin.cons b z) = profile G (fun x y =>
      𝔼 a, 𝔼 t, M (Fin.cons a x) (Fin.cons t y) * (1 + sgn b * G.g a t)) z := by
  unfold profile
  rw [mean_cons (n := n)]
  refine expect_congr rfl fun x _ => ?_
  simp_rw [mean_cons (n := n)]
  rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  simp only [expect_mul, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]

private def localCoeff (G : Gadget X Y) (l : ℝ) (t : Bool) (u : X → ℝ) (v : Y → ℝ) : ℝ :=
  𝔼 a, 𝔼 b, u a * v b * atom G l t a b

private def outer (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ) (x y) := u x * v y

private lemma step (G : Gadget X Y) (l : ℝ)
    (u : (Fin (n+1) → X) → ℝ) (v : (Fin (n+1) → Y) → ℝ) (t : Bool) (s : Word n) :
    coeff G l (Fin.cons t s) (outer u v) =
      coeff G l s (fun x y => localCoeff G l t (headAt u x) (headAt v y)) := by
  unfold coeff
  rw [mean_cons (n := n)]
  refine expect_congr rfl fun x _ => ?_
  simp_rw [mean_cons (n := n)]
  rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  simp only [localCoeff, expect_mul, outer, headAt, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, mul_assoc]

private def left (u : X → ℝ) (a : Option X) : ℝ :=
  match a with
  | none => 𝔼 x, u x
  | some x => (u x - 𝔼 i, u i) / √(Fintype.card X : ℝ)

private def right (G : Gadget X Y) (l : ℝ) (v : Y → ℝ) (a : Option X) : ℝ :=
  match a with
  | none => 𝔼 y, v y
  | some x => (l * 𝔼 y, G.g x y * v y) / √(Fintype.card X : ℝ)

private lemma free (G : Gadget X Y) (l : ℝ) (u : X → ℝ) (v : Y → ℝ) :
    localCoeff G l false u v = left u none * right G l v none := by
  simp only [localCoeff, atom, left, right, Bool.false_eq_true, ite_false, mul_one,
    expect_mul_expect]

omit [Fintype X] in
private lemma sum_div (s : Finset X) (f : X → ℝ) (d : ℝ) :
    (∑ x ∈ s, f x) / d = ∑ x ∈ s, f x / d := by simp only [div_eq_mul_inv, sum_mul]

private lemma active (G : Gadget X Y) (l : ℝ) (u : X → ℝ) (v : Y → ℝ) :
    localCoeff G l true u v = ∑ a : X, left u (some a) * right G l v (some a) := by
  have hc : (𝔼 a, l * 𝔼 y, G.g a y * v y) = 0 := by
    rw [← mul_expect, expect_comm]
    simp_rw [← expect_mul, G.col, zero_mul]
    simp
  simp only [left, right, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _),
    ← sum_div, ← Fintype.expect_eq_sum_div_card]
  simp only [sub_mul, expect_sub_distrib]
  rw [← mul_expect _ _ (𝔼 i, u i), hc, mul_zero, sub_zero]
  unfold localCoeff
  simp only [mul_expect, atom, ↓reduceIte]
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
  ring


private lemma left_energy [Nonempty X] (u : X → ℝ) :
    ∑ a : Option X, left u a ^ 2 ≤ 𝔼 x, u x ^ 2 := by
  rw [Fintype.sum_option]
  simp only [left, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← sum_div,
    ← Fintype.expect_eq_sum_div_card]
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
    ← expect_mul, ← mul_expect]
  exact le_of_eq (by ring)

private lemma right_energy {G : Gadget X Y} {l : ℝ} (hs : Spectral G l) (v : Y → ℝ) :
    ∑ a : Option X, right G l v a ^ 2 ≤ 𝔼 y, v y ^ 2 := by
  rw [Fintype.sum_option]
  simpa only [right, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← sum_div,
    ← Fintype.expect_eq_sum_div_card, add_comm] using hs v

private def energy {Z : Type} [Fintype Z] (u : (Fin n → Z) → ℝ) : ℝ := 𝔼 x, u x ^ 2

private lemma energy_nonneg {Z : Type} [Fintype Z] (u : (Fin n → Z) → ℝ) :
    0 ≤ energy u := expect_nonneg fun _ _ => sq_nonneg _

private def proj {Z : Type} (f : (Z → ℝ) → Option X → ℝ)
    (u : (Fin (n+1) → Z) → ℝ) (a : Option X) (x : Fin n → Z) := f (headAt u x) a

private lemma energy_step {Z : Type} [Fintype Z]
    (f : (Z → ℝ) → Option X → ℝ) (u : (Fin (n+1) → Z) → ℝ)
    (h : ∀ z, ∑ a, f z a ^ 2 ≤ 𝔼 i, z i ^ 2) :
    ∑ a, energy (proj f u a) ≤ energy u := by
  unfold energy
  rw [← expect_sum_comm, mean_cons (n := n)]
  exact expect_le_expect fun x _ => h (headAt u x)

private lemma branch (G : Gadget X Y) (l : ℝ)
    (u : (Fin (n+1) → X) → ℝ) (v : (Fin (n+1) → Y) → ℝ) :
    cost G l (outer u v) ≤
      ∑ a, cost G l (outer (proj left u a) (proj (right G l) v a)) := by
  unfold cost
  rw [← (Fin.consEquiv (n := n) (fun _ => Bool)).sum_comp
    (fun s => |coeff G l s (outer u v)|), Fintype.sum_prod_type, Fintype.sum_bool]
  conv_rhs => rw [sum_comm]
  rw [add_comm, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  change |coeff G l (Fin.cons false s) (outer u v)| +
    |coeff G l (Fin.cons true s) (outer u v)| ≤ _
  rw [step, step, Fintype.sum_option]
  simp only [free, active, coeff, sum_mul, expect_sum_comm, outer, proj]
  exact add_le_add le_rfl (abs_sum_le_sum_abs _ _)

private theorem rankOne_cost [Nonempty X]
    {G : Gadget X Y} {l : ℝ} (hs : Spectral G l)
    (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ) :
    cost G l (outer u v) ≤ √(energy u) * √(energy v) := by
  induction n with
  | zero =>
    simp [cost, coeff, outer, energy, Real.sqrt_sq_eq_abs, abs_mul, Word]
  | succ n ih =>
    apply (branch G l u v).trans
    apply (sum_le_sum fun i _ => ih _ _).trans
    apply (Real.sum_sqrt_mul_sqrt_le univ (fun i => energy_nonneg (proj left u i))
      (fun i => energy_nonneg (proj (right G l) v i))).trans
    exact mul_le_mul (Real.sqrt_le_sqrt (energy_step left u left_energy))
      (Real.sqrt_le_sqrt (energy_step (right G l) v (right_energy hs)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Weighted Fourier ℓ₁ recovery for a single rank-one real matrix. -/
theorem rankOne [Nonempty X] {G : Gadget X Y} {l : ℝ}
    (hl : 0 ≤ l) (hs : Spectral G l)
    (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ) :
    weightedMass l (profile G (fun x y => u x * v y)) ≤
      √(𝔼 x, u x ^ 2) * √(𝔼 y, v y ^ 2) := by
  rw [mass_eq G hl]
  exact rankOne_cost hs u v

/-- Weighted Fourier ℓ₁ recovery for any finite real factorization. Taking
the infimum of this right hand side gives the projective L₂ cost. -/
theorem recovery [Nonempty X] {G : Gadget X Y} {l : ℝ}
    (hl : 0 ≤ l) (hs : Spectral G l) {ι : Type} [Fintype ι]
    (M : (Fin n → X) → (Fin n → Y) → ℝ)
    (u : ι → (Fin n → X) → ℝ) (v : ι → (Fin n → Y) → ℝ)
    (h : ∀ x y, M x y = ∑ i, u i x * v i y) :
    weightedMass l (profile G M) ≤
      ∑ i, √(𝔼 x, u i x ^ 2) * √(𝔼 y, v i y ^ 2) := by
  refine le_trans ?_ (sum_le_sum (s := univ) (fun i _ => rankOne hl hs (u i) (v i)))
  simp_rw [mass_eq G hl]
  unfold cost
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  simp only [coeff, h, sum_mul, expect_sum_comm]
  exact abs_sum_le_sum_abs _ _

variable [Nonempty X] {G : Gadget X Y} {l : ℝ}

/-- The Hilbert factorization form of the estimate. -/
theorem factor_bound (hl : 0 ≤ l) (hs : Spectral G l) {ι : Type} [Fintype ι]
    (M : (Fin n → X) → (Fin n → Y) → ℝ)
    (u : ι → (Fin n → X) → ℝ) (v : ι → (Fin n → Y) → ℝ)
    (h : ∀ x y, M x y = ∑ i, u i x * v i y) :
    weightedMass l (profile G M) ≤
      √(𝔼 x, ∑ i, u i x ^ 2) * √(𝔼 y, ∑ i, v i y ^ 2) := by
  rw [expect_sum_comm, expect_sum_comm]
  exact (recovery hl hs M u v h).trans (Real.sum_sqrt_mul_sqrt_le univ
    (fun i => expect_nonneg (fun _ _ => sq_nonneg _))
    (fun i => expect_nonneg (fun _ _ => sq_nonneg _)))

/-- Taking the infimum over all such bounds yields the γ₂ estimate. -/
theorem gamma_bound [Nonempty Y] (hl : 0 ≤ l) (hs : Spectral G l) {ι : Type} [Fintype ι]
    (M : (Fin n → X) → (Fin n → Y) → ℝ)
    (u : ι → (Fin n → X) → ℝ) (v : ι → (Fin n → Y) → ℝ)
    (h : ∀ x y, M x y = ∑ i, u i x * v i y)
    {A B : ℝ} (hu : ∀ x, ∑ i, u i x ^ 2 ≤ A) (hv : ∀ y, ∑ i, v i y ^ 2 ≤ B) :
    weightedMass l (profile G M) ≤ √A * √B := by
  apply (factor_bound hl hs M u v h).trans
  exact mul_le_mul (Real.sqrt_le_sqrt (expect_le univ_nonempty fun x _ => hu x))
    (Real.sqrt_le_sqrt (expect_le univ_nonempty fun y _ => hv y))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Every entrywise power of a unit-ball factorization has weighted Fourier
mass at most one, with the same gain as the original gadget. -/
theorem moments [Nonempty Y] (hl : 0 ≤ l) (hs : Spectral G l) {ι : Type} [Fintype ι]
    (M : (Fin n → X) → (Fin n → Y) → ℝ)
    (u : ι → (Fin n → X) → ℝ) (v : ι → (Fin n → Y) → ℝ)
    (h : ∀ x y, M x y = ∑ i, u i x * v i y)
    (hu : ∀ x, ∑ i, (u i x)^2 ≤ 1) (hv : ∀ y, ∑ i, (v i y)^2 ≤ 1) (k : ℕ) :
    weightedMass l (profile G (fun x y => M x y ^ k)) ≤ 1 := by
  let lift {Z : Type} (U : ι → Z → ℝ) (t : Fin k → ι) (x : Z) := ∏ j, U (t j) x
  have hpow (x y) : M x y ^ k = ∑ t, lift u t x * lift v t y := by
    simp only [lift, ← prod_mul_distrib, ← Fintype.prod_sum (fun _ : Fin k => fun i => u i x * v i y),
      prod_const, card_univ, Fintype.card_fin, h]
  have hunit {Z : Type} (U : ι → Z → ℝ) (hU : ∀ x, ∑ i, (U i x)^2 ≤ 1) (x : Z) :
      ∑ t, (lift U t x)^2 ≤ 1 := by
    simp only [lift, ← prod_pow, ← Fintype.prod_sum (fun _ : Fin k => fun i => (U i x)^2),
      prod_const, card_univ, Fintype.card_fin]
    exact pow_le_one₀ (sum_nonneg fun _ _ => sq_nonneg _) (hU x)
  simpa using gamma_bound hl hs _ _ _ hpow (hunit u hu) (hunit v hv)

end Signed
end Balanced
