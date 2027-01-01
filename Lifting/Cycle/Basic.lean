module
public import Lifting.FourBit.Algebra.Elimination
public import Mathlib.Data.Fintype.Basic

@[expose] public section
namespace AlgebraicCycle

/-- A closed sequence of ordered column pairs. Both orientations may change
independently at each use. Row indices 0, 1, 2 denote a, r, a' respectively. -/
structure Cycle {X Y : Type*} (g : X → Y → Bool) (I : Type*) where
  next : Equiv.Perm I
  row : I → Fin 3 → X
  col : I → Bool → Y
  p : I → Bool
  q : I → Bool
  first : ∀ i u h, g (row i u) (col i h) = ((h ^^ decide (u = 1)) ^^ p i)
  second : ∀ i u h, u ≠ 1 → g (row i u) (col (next i) h) = ((h ^^ decide (u = 2)) ^^ q i)

end AlgebraicCycle
