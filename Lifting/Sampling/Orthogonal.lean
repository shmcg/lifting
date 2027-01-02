import Lifting.Orthogonal

/-! Measurement of a compressed amplitude matrix. -/
noncomputable section
namespace Arbitrary.Sampling
open Finset

/-- Measure each register in its standard basis and retain just its output label. -/
def measure {I J X Y : Type} [Fintype I] [Fintype J] [DecidableEq X] [DecidableEq Y]
    (D : Matrix I J ℝ) (x : I → X) (y : J → Y) (a : X) (b : Y) : ℝ :=
  ∑ i, ∑ j, if x i = a ∧ y j = b then D i j ^ 2 else 0

alias orthogonal_factorization := Lifting.orthogonal_factorization

end Arbitrary.Sampling
