/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import CslibFrontier.Logics.Propositional.StabbingPlanes.LowerBounds

/-!
# Local input maps for real protocols

These declarations are private in the pinned version of CSLib-frontier.
This excerpt makes them available to the standalone lifting proofs.
-/

public section

noncomputable section

namespace Cslib.Logic.PL.StabbingPlanes

/-- Execute the protocol on locally transformed inputs. Each party applies its own function
before evaluating the first comparison. -/
def RealProtocol.comap {X Y X' Y' Z : Type*} (fa : X' → X) (fb : Y' → Y) :
    RealProtocol X Y Z → RealProtocol X' Y' Z
  | .output z => .output z
  | .query a b l r => .query (a ∘ fa) (b ∘ fb) (l.comap fa fb) (r.comap fa fb)

theorem RealProtocol.run_comap {X Y X' Y' Z : Type*} (fa : X' → X) (fb : Y' → Y)
    (P : RealProtocol X Y Z) (x' : X') (y' : Y') :
    (P.comap fa fb).run x' y' = P.run (fa x') (fb y') := by
  induction P with
  | output _ => rfl
  | query a b l r ihl ihr =>
    dsimp only [RealProtocol.comap, RealProtocol.run, Function.comp_apply]
    split_ifs <;> [exact ihl; exact ihr]

theorem RealProtocol.depth_comap {X Y X' Y' Z : Type*} (fa : X' → X) (fb : Y' → Y)
    (P : RealProtocol X Y Z) : (P.comap fa fb).depth = P.depth := by
  induction P with
  | output _ => rfl
  | query _ _ _ _ ihl ihr =>
    dsimp only [RealProtocol.comap, RealProtocol.depth]
    rw [ihl, ihr]

end Cslib.Logic.PL.StabbingPlanes
