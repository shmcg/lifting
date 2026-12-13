/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

public import CslibFrontier.Computability.Communication.Lifting.DagLifting.CuttingPlanes

/-!
# Splitting an integer inequality between two players

These declarations are private in the pinned version of CSLib-frontier.
This excerpt makes them available to the standalone lifting proofs.
-/

public section

open Cslib.Logic.PL Finset

namespace Cslib.Communication.Lifting

/-- A violated integer inequality is detected by comparing one integer computed
from each side of a variable partition. -/
theorem exists_weights_not_holds_iff {X Y : Type*} [Finite X] [Finite Y]
    (J : Ineq (X ⊕ Y)) :
    ∃ (a : (X → Bool) → ℤ) (b : (Y → Bool) → ℤ),
      ∀ x y, a x < b y ↔ ¬ J.Holds (Sum.elim x y) := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  refine ⟨fun x => ∑ u : X, J.coeff (.inl u) * (x u).toInt,
          fun y => J.bound - ∑ w : Y, J.coeff (.inr w) * (y w).toInt, fun x y => ?_⟩
  have hs : J.lhs (Sum.elim x y) =
      (∑ u : X, J.coeff (.inl u) * (x u).toInt) +
      (∑ w : Y, J.coeff (.inr w) * (y w).toInt) := by
    rw [Ineq.lhs_eq_sum]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp only [Ineq.Holds, hs, not_le]
  omega

end Cslib.Communication.Lifting
