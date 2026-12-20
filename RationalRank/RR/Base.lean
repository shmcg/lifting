import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Base

open Finset

namespace RR

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Adding a block outside the base flips the value. -/
def Change (f : Finset ι → Bool) (W A : Finset ι) : Prop :=
  Disjoint W A ∧ f (W ∪ A) ≠ f W

/-- An inclusion-minimal change at the given base. -/
def Minimal (f : Finset ι → Bool) (W A : Finset ι) : Prop :=
  Change f W A ∧ ∀ B ⊂ A, f (W ∪ B) = f W

/-- All inclusion-minimal changes at one base. -/
noncomputable def minChanges (f : Finset ι → Bool) (W : Finset ι) : Finset (Finset ι) := by
  classical exact univ.filter (Minimal f W)

@[simp] theorem mem_minChanges {f : Finset ι → Bool} {W A : Finset ι} :
    A ∈ minChanges f W ↔ Minimal f W A := by
  classical simp [minChanges]

/-- At most b pairwise disjoint changes coexist at any base. -/
def PackBound (f : Finset ι → Bool) (b : ℕ) : Prop :=
  ∀ (W : Finset ι) (n : ℕ) (A : Fin n → Finset ι),
    (∀ i, Change f W (A i)) → (Pairwise fun i j => Disjoint (A i) (A j)) → n ≤ b

/-- Every nonempty finite list of changes has a coordinate appearing in at least a 1/β fraction. Repetitions are allowed. -/
def Load (f : Finset ι → Bool) (β : ℕ) : Prop :=
  ∀ (W : Finset ι) (n : ℕ) (A : Fin n → Finset ι), 0 < n →
    (∀ i, Change f W (A i)) → ∃ j, n ≤ β * (univ.filter fun i => j ∈ A i).card

/-- Two support matrices with a common exponential rank bound. -/
structure Witness (𝔽 : Type) [Field 𝔽] (f : Finset ι → Bool) (K : ℕ) where
  M : Bool → Matrix (Finset ι) (Finset ι) 𝔽
  spec : ∀ c X Y, M c X Y ≠ 0 ↔ f (X ∩ Y) = c
  bound : ∀ c, (M c).rank ≤ 2^K

end RR
