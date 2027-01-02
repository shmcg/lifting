module

public import Lifting.Balanced.Smooth.LastCut
public import Lifting.Balanced.SOSGram

@[expose] public section

/-! Mean-square approximation on an arbitrary contracting channel. -/
noncomputable section
open Finset Matrix
open scoped MatrixOrder
namespace SmoothLift
set_option linter.concreteInstances false
variable [sys : System]

/-- Fiber smoothing estimate for all arities and matrix sizes. -/
def Estimate (C c : ℝ) : Prop :=
  ∀ (n r d : ℕ) (A : (Fin n → sys.X) → Mat (Fin r)), (∀ x, (A x).PosSemidef) →
  (∀ x, (A x).trace ≤ 1) →
  ∃ (J : Type) (_ : Fintype J) (H : (Fin n → sys.Y) → Matrix J (Fin r) ℝ),
    (∀ i j, Balanced.Swap.DegreeLT d (fun w => H w i j)) ∧
    (∑ w : Fin n → sys.Y, (∏ i, sys.output (w i)) *
      Balanced.Swap.frobSq ((∑ x : Fin n → sys.X, (∏ i, sys.posterior (w i) (x i)) • A x)
        - (H w)ᴴ * H w)) ≤ (C * Real.exp (-c * d))^2

end SmoothLift
