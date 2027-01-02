module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
A positive matrix converts operator norm error into scalar error, at
a cost of its trace. All norms on matrices are Euclidean operator norms.
-/

@[expose] public section

open scoped MatrixOrder Matrix.Norms.L2Operator
open Matrix Finset
namespace SOSLift

private lemma quad_abs_bound {R : Type} [Fintype R] [DecidableEq R]
    (A : Matrix R R ℝ) (x : R → ℝ) :
    |x ⬝ᵥ (A *ᵥ x)| ≤ ‖A‖ * (x ⬝ᵥ x) := by
  let u : EuclideanSpace ℝ R := WithLp.toLp 2 x
  have h : ‖toEuclideanLin A u‖ ≤ ‖A‖ * ‖u‖ := by
    rw [l2_opNorm_def]
    exact ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A).le_opNorm u
  have h' := (abs_real_inner_le_norm (toEuclideanLin A u) u).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg u))
  rw [mul_assoc, ← sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct,
    toLpLin_apply] at h'
  simp only [Real.norm_eq_abs, sq_abs] at h'
  simpa only [u, WithLp.ofLp_toLp, star_trivial, sq, dotProduct] using h'

theorem trace_bound {R : Type} [Fintype R] [DecidableEq R] (A B : Matrix R R ℝ)
    (hB : B.PosSemidef) : |(A * B).trace| ≤ ‖A‖ * B.trace := by
  obtain ⟨C,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr hB)
  rw [star_eq_conjTranspose, trace_mul_cycle', trace_mul_comm Cᴴ C]
  simp only [Matrix.trace, diag_apply, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  simpa only [Matrix.mul_apply, conjTranspose_apply, star_trivial, mulVec, dotProduct]
    using quad_abs_bound A (C i)

end SOSLift
