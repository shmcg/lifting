module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Rectangle indicators -/
@[expose] public section

namespace Collision
noncomputable section
def rect {X Y : Type} [DecidableEq X] [DecidableEq Y] (A : Finset X) (B : Finset Y) (x : X) (y : Y) : ℝ :=
  if x ∈ A ∧ y ∈ B then 1 else 0
end
end Collision
