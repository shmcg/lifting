/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Module.LinearMap.Defs

/-! # A signed test on a promise problem -/

@[expose] public section

namespace Cslib.Communication.Hierarchy.AM

open scoped Classical

/-- A signed test which is small on rectangles and large on nonnegative
functions with a prescribed gap on the yes and no parts of the promise. -/
structure SeparatorOn {X Y : Type} (f N : X → Y → Prop) (d : ℕ) where
  /-- The signed test. -/
  eval : (X → Y → ℝ) →ₗ[ℝ] ℝ
  /-- Bound for each rectangle. -/
  rect : ∀ (a : X → Prop) (b : Y → Prop),
    |eval (fun x y => if a x ∧ b y then 1 else 0)| ≤ 1 / 2^d
  /-- Required gap, with no upper bound on the positive inputs. -/
  gap : ∀ H : X → Y → ℝ, (∀ x y, 0 ≤ H x y) →
    (∀ x y, f x y → 5/12 ≤ H x y) → (∀ x y, N x y → H x y ≤ 1/3) →
    1/20 ≤ eval H

end Cslib.Communication.Hierarchy.AM
