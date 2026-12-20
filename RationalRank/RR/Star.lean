import RR.Rank

namespace RR

open Finset

variable {ι : Type} [DecidableEq ι]

/-- The disjoint changes at U all fit under the same upper endpoint T. -/
def Star (f : Finset ι → Bool) (c : Bool) (t : ℕ) (U T : Finset ι) : Prop :=
  U ⊆ T ∧ f U = c ∧ ∃ A : Fin t → Finset ι,
    (∀ i, Change f U (A i) ∧ A i ⊆ T) ∧ Pairwise fun i j => Disjoint (A i) (A j)

/-- A star between the known ones Y and some remaining input. -/
def Active (f : Finset ι → Bool) (Y : Finset ι) (Ω : Finset (Finset ι)) (c : Bool)
    (t : ℕ) : Prop := ∃ U T, Y ⊆ U ∧ T ∈ Ω ∧ Star f c t U T

/-- An attained maximum number of jointly feasible changes for one color. -/
def TopSize (f : Finset ι → Bool) (Y : Finset ι) (Ω : Finset (Finset ι)) (c : Bool)
    (t : ℕ) : Prop := Active f Y Ω c t ∧ ∀ n, Active f Y Ω c n → n ≤ t

/-- D lies under T and certifies a monochromatic interval ending at U. -/
def Serves (f : Finset ι → Bool) (c : Bool) (U T D : Finset ι) : Prop :=
  D ⊆ T ∧ ∀ V, D ∩ U ⊆ V → V ⊆ U → f V = c

/-- Every star of the specified size has a label in the family C. -/
def Covers (f : Finset ι → Bool) (Y : Finset ι) (Ω : Finset (Finset ι)) (c : Bool)
    (t : ℕ) (C : Finset (Finset ι)) : Prop :=
  ∀ U T, Y ⊆ U → T ∈ Ω → Star f c t U T → ∃ D ∈ C, Serves f c U T D

end RR
