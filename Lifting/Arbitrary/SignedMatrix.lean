import Lifting.Arbitrary.Expansion
import Lifting.Balanced.SignedMatrix

/-! Factorization and rank bounds for arbitrary gadgets with signed recovery. -/
noncomputable section
namespace Arbitrary.Signed
open Balanced (weightedMass fourier)
open Finset
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y]
variable {n : ℕ} {G : Gadget X Y} {l : ℝ}

theorem recovery
    (hl : 0 ≤ l) (hs : SignedRecovery G l) {ι : Type} [Fintype ι]
    (M : (Fin n → X) → (Fin n → Y) → ℝ)
    (u : ι → (Fin n → X) → ℝ) (v : ι → (Fin n → Y) → ℝ)
    (h : ∀ x y, M x y = ∑ i, u i x * v i y) :
    weightedMass l (profile G M) ≤
      ∑ i, √(𝔼 x, u i x ^ 2) * √(𝔼 y, v i y ^ 2) := by
  refine le_trans ?_ (sum_le_sum (s := univ) (fun i _ => hs n (u i) (v i)))
  simp only [weightedMass, fourier, profile, h, sum_mul, expect_sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_nonneg hl _)

/-- The Hilbert factorization form of the estimate. -/
theorem factor_bound (hl : 0 ≤ l) (hs : SignedRecovery G l) {ι : Type} [Fintype ι]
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
theorem gamma_bound [Nonempty X] [Nonempty Y] (hl : 0 ≤ l) (hs : SignedRecovery G l) {ι : Type} [Fintype ι]
    (M : (Fin n → X) → (Fin n → Y) → ℝ)
    (u : ι → (Fin n → X) → ℝ) (v : ι → (Fin n → Y) → ℝ)
    (h : ∀ x y, M x y = ∑ i, u i x * v i y)
    {A B : ℝ} (hu : ∀ x, ∑ i, u i x ^ 2 ≤ A) (hv : ∀ y, ∑ i, v i y ^ 2 ≤ B) :
    weightedMass l (profile G M) ≤ √A * √B := by
  apply (factor_bound hl hs M u v h).trans
  exact mul_le_mul (Real.sqrt_le_sqrt (expect_le univ_nonempty fun x _ => hu x))
    (Real.sqrt_le_sqrt (expect_le univ_nonempty fun y _ => hv y))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Signed recovery in terms of ordinary real rank and RMS entry size. -/
theorem matrix_bound (hl : 0 ≤ l) (hs : SignedRecovery G l)
    (M : Matrix (Fin n → X) (Fin n → Y) ℝ) :
    weightedMass l (profile G M) ≤
      √(M.rank : ℝ) * √(𝔼 x, 𝔼 y, M x y ^ 2) :=
  Balanced.Signed.matrix_bound_of_factor M (factor_bound hl hs M)

end Arbitrary.Signed
