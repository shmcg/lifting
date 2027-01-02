module

public import Lifting.Balanced.SOSBasic
public import Lifting.Balanced.Signed
public import Lifting.Balanced.Channel

@[expose] public section

/-!
Realizing uniform fiber averages by the swap channel. The conditional
expectation is set to zero on words of density zero. Both its weighted
defining identity and the final uniform profile are insensitive to this choice.
-/

noncomputable section
namespace Balanced.Swap
open Finset
open scoped BigOperators
open PairChannel
variable {n : ℕ} {X Y I T : Type} [PairChannel T X Y] [Fintype X] [Fintype Y]

def pairProfile (G : T) (M : (Fin n → X) → (Fin n → Y) → ℝ) (z : Word n) : ℝ :=
  𝔼 x, 𝔼 y, M x y * ∏ i, dens G (z i) (x i) (y i)

def first (w : Pairs n Y) : Fin n → Y := fun i => (w i).1

def density (G : T) (w : Pairs n Y) : ℝ := ∏ i, pairMass G (w i)

def kernel (G : T) (x : Fin n → X) (w : Pairs n Y) : ℝ :=
  ∏ i, pair G (x i) (w i)

lemma density_invariant (G : T) [UniformPair G] : Invariant (density G (n := n)) := by
  intro z w
  refine prod_congr rfl fun i _ => ?_
  cases h : z i <;> simp [act, h, UniformPair.swap (G := G)]

omit [Fintype X] [Fintype Y] in
lemma kernel_nonneg (G : T) (x : Fin n → X) (w : Pairs n Y) :
    0 ≤ kernel G x w := prod_nonneg fun _ _ => PairChannel.nn G _ _

omit [Fintype Y] in
lemma density_eq (G : T) (w : Pairs n Y) :
    density G w = 𝔼 x, kernel G x w :=
  (Signed.tensorMean (fun i x => pair G x (w i))).symm

omit [Fintype Y] in
lemma density_nonneg (G : T) (w : Pairs n Y) :
    0 ≤ density G w := by
  rw [density_eq]
  exact expect_nonneg fun _ _ => kernel_nonneg _ _ _

def smooth (G : T) (A : (Fin n → X) → I → ℝ) (w : Pairs n Y) (i : I) : ℝ :=
  (𝔼 x, kernel G x w * A x i) / density G w

omit [Fintype Y] in
lemma smooth_eq (G : T) (A : (Fin n → X) → I → ℝ) (w : Pairs n Y) (i : I) :
    density G w * smooth G A w i = 𝔼 x, kernel G x w * A x i := by
  by_cases h : density G w = 0
  · rw [h, zero_mul]
    rw [density_eq] at h
    have hn := (expect_eq_zero_iff_of_nonneg (s := univ)
      (fun x _ => kernel_nonneg G x w)).mp h
    simp only [hn _ (mem_univ _), zero_mul, expect_const_zero]
  · unfold smooth
    exact mul_div_cancel₀ _ h

def pairEquiv (n : ℕ) (Y : Type) :
    ((Fin n → Y) × (Fin n → Y)) ≃ Pairs n Y where
  toFun p i := (p.1 i, p.2 i)
  invFun w := (fun i => (w i).1, fun i => (w i).2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma pair_mean (f : Pairs n Y → ℝ) :
    (𝔼 w, f w) = 𝔼 u : Fin n → Y, 𝔼 v : Fin n → Y, f (fun i => (u i, v i)) := by
  rw [← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (pairEquiv n Y) _ _ fun _ => rfl).symm

omit [Fintype X] [Fintype Y] in
private lemma kernel_swap (G : T) (x : Fin n → X) (z : Word n) (u v : Fin n → Y) :
    kernel G x (act z (fun i => (u i, v i))) =
    (∏ i, dens G (z i) (x i) (u i)) * (∏ i, dens G (!(z i)) (x i) (v i)) := by
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases h : z i <;> simp [act,h,PairChannel.split, mul_comm]

lemma kernel_marginal [Nonempty Y] (G : T) [UniformPair G] (x : Fin n → X)
    (z : Word n) (f : (Fin n → Y) → ℝ) :
    (𝔼 w, kernel G x (act z w) * f (first w)) =
      𝔼 y, f y * ∏ i, dens G (z i) (x i) (y i) := by
  rw [pair_mean]
  refine expect_congr rfl fun u _ => ?_
  simp_rw [kernel_swap]
  have hu (v : Fin n → Y) : first (fun i => (u i,v i)) = u := rfl
  simp only [hu, ← expect_mul, ← mul_expect]
  rw [Signed.tensorMean (fun i v => dens G (!(z i)) (x i) v)]
  simp only [UniformPair.row (G := G), prod_const_one, mul_one]
  exact mul_comm _ _

variable [Nonempty Y]

lemma weighted_marginal [Nonempty X] (G : T) [UniformPair G] (f : (Fin n → Y) → ℝ) :
    (𝔼 w, density G w * f (first w)) = 𝔼 y, f y := by
  have he : (𝔼 w, density G w * f (first w)) = 𝔼 x : Fin n → X, 𝔼 w,
      kernel G x w * f (first w) := by
    simp_rw [density_eq, expect_mul]
    rw [expect_comm]
  let z : Word n := fun _ => false
  have ha (w : Pairs n Y) : act z w = w := by funext i; simp [act,z]
  have hx (x : Fin n → X) := kernel_marginal G x z f
  simp_rw [ha] at hx
  rw [he]
  simp_rw [hx]
  rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  rw [← mul_expect, Signed.tensorMean (fun i x => dens G (z i) x (y i))]
  simp only [UniformPair.col (G := G), prod_const_one, mul_one]

variable [Fintype I]

/-- Exact identity with the uniform fiber average for any finite list of factors. -/
theorem pairProfile_eq (G : T) [UniformPair G] (A : (Fin n → X) → I → ℝ) (B : (Fin n → Y) → I → ℝ) :
    pairProfile G (fun x y => ∑ i, A x i * B y i) =
      corr (density G) (smooth G A) (fun w => B (first w)) := by
  funext z
  unfold pairProfile corr
  symm
  calc
    _ = 𝔼 w, 𝔼 x, kernel G x (act z w) * ∑ i, A x i * B (first w) i := by
      refine expect_congr rfl fun w _ => ?_
      conv_lhs => arg 1; rw [← density_invariant G z w]
      simp only [mul_sum, expect_sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, smooth_eq, expect_mul]
      simp only [mul_assoc]
    _ = _ := by
      rw [expect_comm]
      refine expect_congr rfl fun x _ => ?_
      exact kernel_marginal G x z (fun y => ∑ i, A x i * B y i)

/-- Any approximant to the conditioned first factor yields an approximation in
Fourier ℓ₁ to the actual profile. The weighted Gram error and the Frobenius
energy of the other factor suffice. -/
theorem pairProfile_transfer [Nonempty X] (G : T) [UniformPair G] (A : (Fin n → X) → I → ℝ)
    (B : (Fin n → Y) → I → ℝ) (P : Pairs n Y → I → ℝ) :
    (∑ s, |fourier (fun z => pairProfile G (fun x y => ∑ i, A x i * B y i) z -
      corr (density G) P (fun w => B (first w)) z) s|)^2 ≤
      energy (density G) (fun w i => smooth G A w i - P w i) *
        (𝔼 y, ∑ i, B y i ^ 2) := by
  have he : (fun z => pairProfile G (fun x y => ∑ i, A x i * B y i) z -
      corr (density G) P (fun w => B (first w)) z) =
      corr (density G) (fun w i => smooth G A w i - P w i) (fun w => B (first w)) := by
    rw [pairProfile_eq]
    funext z
    simp only [corr, sub_mul, sum_sub_distrib, mul_sub, expect_sub_distrib]
  rw [he, ← weighted_marginal G (fun y => ∑ i, B y i ^ 2)]
  exact fourier_transfer (density_invariant G) (density_nonneg G) _ (fun w => B (first w))

theorem profile_eq (G : Gadget X Y) (A : (Fin n → X) → I → ℝ) (B : (Fin n → Y) → I → ℝ) :
    profile G (fun x y => ∑ i, A x i * B y i) =
      corr (density G) (smooth G A) (fun w => B (first w)) :=
  pairProfile_eq G A B

theorem profile_transfer [Nonempty X] (G : Gadget X Y) (A : (Fin n → X) → I → ℝ)
    (B : (Fin n → Y) → I → ℝ) (P : Pairs n Y → I → ℝ) :
    (∑ s, |fourier (fun z => profile G (fun x y => ∑ i, A x i * B y i) z -
      corr (density G) P (fun w => B (first w)) z) s|)^2 ≤
      energy (density G) (fun w i => smooth G A w i - P w i) *
        (𝔼 y, ∑ i, B y i ^ 2) :=
  pairProfile_transfer G A B P

end Balanced.Swap
