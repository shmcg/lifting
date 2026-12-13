/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Powerset

/-! # Boolean moment matrices indexed by small subsets -/

@[expose] public section

namespace Cslib.Communication.Hierarchy

abbrev Faces (V : Type) (d : ℕ) := {s : Finset V // s.card ≤ d}

variable {V F : Type} [DecidableEq V]

/-- The two degrees can differ. An index appearing on both sides is used just once. -/
noncomputable def moment (μ : Finset V → F) (d e : ℕ) : Matrix (Faces V d) (Faces V e) F :=
  Matrix.of fun A B => μ (A.val ∪ B.val)

end Cslib.Communication.Hierarchy
