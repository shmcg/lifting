/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.Universal

/-!
# Reversing the top gate by sending the leaf bits

At fixed positive depth, either polarity of constant cost forces constant
cost in the other. No finiteness assumption on the original inputs is needed.
-/

public section

namespace Cslib.Communication.Hierarchy

variable {X Y : Type} {k t : ℕ} {f : X → Y → Prop}

/-- Alice supplies her membership bit at each leaf. Bob can then evaluate
the complement of the entire tree. -/
theorem S.flip_bound (h : S k t f) (hk : 1 ≤ k) : P k ((2 ^ t) ^ k) f := by
  obtain ⟨a, b, hab⟩ := h.to_tree
  have hu := S.enumerate hk (card_input k t).le (U k t)
  exact (hu.pull a b).congr fun x y => not_congr (hab x y).symm

/-- The same cost bound for the reverse simulation. -/
theorem P.flip_bound (h : P k t f) (hk : 1 ≤ k) : S k ((2 ^ t) ^ k) f := by
  obtain ⟨a, b, hab⟩ := h.to_U
  have hu := S.enumerate hk (card_input k t).le (U k t)
  exact (hu.pull a b).congr fun x y => (hab x y).symm

end Cslib.Communication.Hierarchy
