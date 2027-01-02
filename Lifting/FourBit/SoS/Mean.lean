module

public import Lifting.Balanced.SOSMain
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import CslibFrontier.Foundations.Data.Finset.Expect

@[expose] public section

open Finset
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
namespace SOSLift

/-- Under the uniform observation law, the mean operator norm is at most
the root mean square Frobenius norm. -/
theorem mean_op_le {n r : ℕ} (F : (Fin n → Fin 4 × Bool) → Matrix (Fin r) (Fin r) ℝ)
    {E : ℝ} (hE : 0 ≤ E)
    (he : (∑ w : Fin n → Fin 4 × Bool, (∏ _i : Fin n, (1/8:ℝ)) *
      Balanced.Swap.frobSq (F w)) ≤ E^2) :
    (𝔼 p : (Fin n → Fin 4) × (Fin n → Bool), ‖F (fun i => (p.1 i, p.2 i))‖) ≤ E := by
  let e : ((Fin n → Fin 4) × (Fin n → Bool)) ≃ (Fin n → Fin 4 × Bool) :=
    ⟨fun p i => (p.1 i, p.2 i), fun w => (fun i => (w i).1, fun i => (w i).2),
      fun _ => rfl, fun _ => rfl⟩
  refine (Fintype.expect_equiv e _ (fun w => ‖F w‖) (fun _ => rfl)).le.trans ?_
  refine le_of_sq_le_sq ?_ hE
  refine (sq_expect_le_expect_sq univ (fun w => ‖F w‖)).trans ?_
  refine le_trans (b := 𝔼 w, Balanced.Swap.frobSq (F w))
    (expect_le_expect fun w _ => SmoothLift.Projection.op_sq_le_frobSq (F w)) ?_
  simpa [expect_eq_sum_div_card, Fintype.card_fun, ← Finset.mul_sum, div_eq_inv_mul]
    using he

end SOSLift
