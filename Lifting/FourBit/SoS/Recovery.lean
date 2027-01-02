module

public import Lifting.FourBit.SoS.Degree
public import Lifting.FourBit.Gadget
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.Order.BigOperators.Expect

/-! # Root degree, sums of squares and approximate PSD factorizations -/

@[expose] public section

noncomputable section
open scoped BigOperators
open Matrix Finset
namespace SOSLift
open Gadget
variable {ι : Type}
abbrev Addr (ι : Type) := ι → Fin 4
abbrev Col (ι : Type) := ι → Fin 4

def Separated (d : ℕ) (f : Word ι → ℝ) (δ : ℝ) : Prop :=
  ∀ g, SOS d g → ∀ ε, (∀ z, |g z - f z| ≤ ε) → δ ≤ ε

def ApproxPSD (r : ℕ) (f : Word ι → ℝ) (ξ : ℝ) : Prop :=
  ∃ (A : Addr ι → Mat (Fin r)) (B : Col ι → Mat (Fin r)),
    (∀ x, (A x).PosSemidef) ∧ (∀ b, (B b).PosSemidef) ∧
    ∀ x b, |(A x * B b).trace - f (word x b)| ≤ ξ

end SOSLift
