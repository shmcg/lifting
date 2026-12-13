/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.Basic

/-! # Uniform local shifts on a positive fiber -/

@[expose] public section

namespace Cslib.Communication.Hierarchy

/-- Local maps preserving soundness such that every positive input visits
each positive input exactly once when the seed runs over its domain. -/
def UniformShifts {X Y : Type} (f : X → Y → Prop) : Prop :=
  ∃ (G : Type) (_ : Fintype G), Nonempty G ∧ ∃ (a : G → X → X) (b : G → Y → Y),
    (∀ g x y, f (a g x) (b g y) → f x y) ∧
    ∀ x y, f x y → ∃ e : G ≃ {p : X × Y // f p.1 p.2}, ∀ g, (e g).val = (a g x, b g y)

/-- Number of pairs satisfying a predicate. -/
noncomputable def mass {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Prop) : ℕ := by
  classical
  exact Fintype.card {p : X × Y // f p.1 p.2}

end Cslib.Communication.Hierarchy
