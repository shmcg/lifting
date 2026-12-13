/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.Blocks
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Arthur–Merlin communication with finite public randomness -/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM

open scoped Classical

/-- A uniform public tape from a finite space. -/
def prob {R : Type} [Fintype R] (E : R → Prop) : ℝ :=
  ((Finset.univ.filter E).card : ℝ) / Fintype.card R

/-- Arthur draws a public tape and Merlin supplies a rectangle index.
The acceptance probability is at least a on yes inputs, at most b on no inputs. -/
def Has {X Y : Type} (t : ℕ) (a b : ℝ) (f : X → Y → Prop) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R) (g : R → X → Y → Prop),
    (∀ r, S 1 t (g r)) ∧
    (∀ x y, f x y → a ≤ prob (fun r => g r x y)) ∧
    (∀ x y, ¬ f x y → prob (fun r => g r x y) ≤ b)

def disj (n : ℕ) (x y : Word n) : Prop := ∀ i, ¬ (x i = true ∧ y i = true)

def tribesRect (r n : ℕ) (x y : Fin r → Word n) : Prop :=
  ∀ i, ∃ j, x i j = true ∧ y i j = true

end Cslib.Communication.Hierarchy.AM
