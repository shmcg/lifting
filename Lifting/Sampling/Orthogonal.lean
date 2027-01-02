import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank

/-! An orthonormal basis of the row space gives a compressed amplitude matrix. -/
noncomputable section
namespace Arbitrary.Sampling
open Finset

/-- Measure each register in its standard basis and retain just its output label. -/
def measure {I J X Y : Type} [Fintype I] [Fintype J] [DecidableEq X] [DecidableEq Y]
    (D : Matrix I J ℝ) (x : I → X) (y : J → Y) (a : X) (b : Y) : ℝ :=
  ∑ i, ∑ j, if x i = a ∧ y j = b then D i j ^ 2 else 0

theorem orthogonal_factorization {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℝ) :
    ∃ (U : Matrix I (Fin M.rank) ℝ) (V : Matrix J (Fin M.rank) ℝ),
      (∀ i j, M i j = ∑ t, U i t * V j t) ∧
      (∀ t s, ∑ j, V j t * V j s = if t = s then 1 else 0) ∧
      (∀ i, ∑ t, U i t ^ 2 = ∑ j, M i j ^ 2) := by
  classical
  let e := (WithLp.linearEquiv 2 ℝ (J → ℝ)).symm
  let W := (Submodule.span ℝ (Set.range M.row)).map e.toLinearMap
  have hr : Module.finrank ℝ W = M.rank :=
    (e.finrank_map_eq _).trans M.finrank_span_range_row
  rw [← hr]
  let c (i : I) : W :=
    ⟨e (M.row i), M.row i, Submodule.subset_span (Set.mem_range_self i), rfl⟩
  let B := stdOrthonormalBasis ℝ W
  let f := e.symm.toLinearMap.comp W.subtype
  have hs (w : W) : ∑ j, (f w j)^2 = ‖w‖^2 := by
    change (∑ j, (w.val.ofLp j)^2) = ‖w.val‖^2
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hc (i : I) : f (c i) = M.row i := e.symm_apply_apply _
  refine ⟨Matrix.of fun i t => (B.repr (c i)).ofLp t, Matrix.of fun j t => f (B t) j, ?_, ?_, ?_⟩
  · intro i j
    have h := congrArg f (B.sum_repr (c i))
    rw [map_sum, hc] at h
    simp only [map_smul] at h
    have hj := congrFun h.symm j
    rw [Finset.sum_apply] at hj
    simpa only [Pi.smul_apply, smul_eq_mul] using! hj
  · intro t s
    have ho := (orthonormal_iff_ite.mp B.orthonormal) t s
    rw [Submodule.coe_inner, PiLp.inner_apply] at ho
    rw [← ho]
    refine sum_congr rfl fun j _ => ?_
    change f (B t) j * f (B s) j = inner ℝ (f (B t) j) (f (B s) j)
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  · intro i
    have he := hs (c i)
    rw [hc, ← B.repr.norm_map, EuclideanSpace.norm_sq_eq] at he
    simpa only [Real.norm_eq_abs, sq_abs] using! he.symm

end Arbitrary.Sampling
