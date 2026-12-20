import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace PCL
open scoped Classical
noncomputable section
def vol {X : Type} [Fintype X] (S : Set X) : ℝ := (S.ncard : ℝ) / Fintype.card X

def Bad {I : Type} {m : ℕ} (r : ℕ) (B : Set (I → Fin m → Bool))
    (g : I → Fin m) (y : I → Fin m → Bool) : Prop :=
  y ∈ B ∧ ¬ ∃ s : Finset I, s.card ≤ r ∧ ∀ z : I → Bool, (∀ i ∈ s, z i = y i (g i)) →
    ∃ y' ∈ B, (fun i => y' i (g i)) = z

structure RectDAG (X Y Z : Type) (R : X → Y → Z → Prop) (s : ℕ) where
  A : Fin s → Set X
  B : Fin s → Set Y
  root : Fin s
  rootA : A root = Set.univ
  rootB : B root = Set.univ
  step : ∀ v, (∃ z, ∀ x ∈ A v, ∀ y ∈ B v, R x y z) ∨
    ∃ u w : Fin s, u < v ∧ w < v ∧ ∀ x ∈ A v, ∀ y ∈ B v,
      (x ∈ A u ∧ y ∈ B u) ∨ (x ∈ A w ∧ y ∈ B w)

def Tseitin {I V : Type} (star : V → Finset I) (charge : V → ZMod 2)
    (z : I → Bool) (v : V) : Prop :=
  (∑ i ∈ star v, (if z i then (1 : ZMod 2) else 0)) ≠ charge v

def cube (K : Type) [Field K] {I : Type} (S : Finset I) (v : I → Bool) : (I → Bool) → K :=
  fun z => if ∀ i ∈ S, z i = v i then 1 else 0

/-- Subcube lines. Each summand refines an earlier cube by multiplication by fresh
literals. The linear combination is an identity of multilinear polynomials. -/
inductive PC (K : Type) [Field K] {I Z : Type} [Fintype I] [DecidableEq I]
    (R : (I → Bool) → Z → Prop) (D : ℕ) : Finset I → (I → Bool) → Prop where
  | start {S : Finset I} {v : I → Bool} (size : S.card ≤ D)
      (valid : ∃ a, ∀ z : I → Bool, (∀ i ∈ S, z i = v i) → R z a) :
      PC K R D S v
  | step {S : Finset I} {v : I → Bool} (size : S.card ≤ D)
      (L : Set (Finset I × (I → Bool))) (base : (Finset I × (I → Bool)) → Finset I × (I → Bool))
      (small : ∀ p ∈ L, p.1.card ≤ D) (sub : ∀ p ∈ L, (base p).1 ⊆ p.1)
      (agree : ∀ p ∈ L, ∀ i ∈ (base p).1, p.2 i = (base p).2 i)
      (known : ∀ p ∈ L, PC K R D (base p).1 (base p).2)
      (eqn : cube K S v ∈ Submodule.span K ((fun p : Finset I × (I → Bool) => cube K p.1 p.2) '' L)) :
      PC K R D S v

def Refutes (K : Type) [Field K] {I Z : Type} [Fintype I] [DecidableEq I]
    (R : (I → Bool) → Z → Prop) (D : ℕ) : Prop := PC K R D ∅ (fun _ => false)

end
end PCL
