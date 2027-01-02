import Lifting.Balanced.SignedRank
import Lifting.Orthogonal

/-! The rank form of signed recovery follows from an orthonormal basis
of the column space. No singular value decomposition is needed. -/
noncomputable section
namespace Balanced.Signed
open Finset
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Convert a bound for every Hilbert factorization into a rank and RMS bound. -/
theorem matrix_bound_of_factor (M : Matrix X Y ℝ) {C : ℝ}
    (bound : ∀ (u : Fin M.rank → X → ℝ) (v : Fin M.rank → Y → ℝ),
      (∀ x y, M x y = ∑ i, u i x * v i y) →
      C ≤ √(𝔼 x, ∑ i, u i x ^ 2) * √(𝔼 y, ∑ i, v i y ^ 2)) :
    C ≤ √(M.rank : ℝ) * √(𝔼 x, 𝔼 y, M x y ^ 2) := by
  have h := Lifting.orthogonal_factorization M.transpose
  rw [Matrix.rank_transpose M] at h
  simp only [Matrix.transpose_apply] at h
  obtain ⟨v,u,he,hu,hv⟩ := h
  apply (bound (fun i x => u x i) (fun i y => v y i)
    (fun x y => (he y x).trans (sum_congr rfl fun _ _ => mul_comm _ _))).trans
  rw [expect_sum_comm]
  have hnorm (i) : ∑ x, u x i ^ 2 = 1 := by simpa [sq] using hu i i
  simp_rw [Fintype.expect_eq_sum_div_card, hnorm, hv]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div]
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [sum_comm]
  exact le_of_eq (by ring)

variable [Nonempty X] {n : ℕ} {G : Gadget X Y} {l : ℝ}

/-- Signed recovery in terms of ordinary real rank and RMS entry size. -/
theorem matrix_bound (hl : 0 ≤ l) (hs : Spectral G l)
    (M : Matrix (Fin n → X) (Fin n → Y) ℝ) :
    weightedMass l (profile G M) ≤
      √(M.rank : ℝ) * √(𝔼 x, 𝔼 y, M x y ^ 2) :=
  matrix_bound_of_factor M (factor_bound hl hs M)

end Balanced.Signed
