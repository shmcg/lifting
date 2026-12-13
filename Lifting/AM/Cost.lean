/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Probability

/-! # Minimum Arthur–Merlin witness length -/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM

open scoped Classical

variable {X Y : Type} {t : ℕ} {a b : ℝ} {f : X → Y → Prop}

theorem Has.exact (h : S 1 t f) (ha : a ≤ 1) (hb : 0 ≤ b) : Has t a b f := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ => f, fun _ => h, ?_, ?_⟩
  · intro x y hxy
    simpa [hxy, prob] using ha
  · intro x y hxy
    simpa [hxy, prob] using hb


/-- The least witness length. For infeasible parameters the default is zero. -/
def minCost (a b : ℝ) (f : X → Y → Prop) : ℕ :=
  if h : ∃ n, Has n a b f then Nat.find h else 0

theorem Has.cost_le (h : Has t a b f) : minCost a b f ≤ t := by
  have e : ∃ n, Has n a b f := ⟨t, h⟩
  rw [minCost, dite_eq_left e]
  exact Nat.find_min' e h

variable [Fintype X] [Nonempty X]

theorem minCost_upper (ha : a ≤ 1) (hb : 0 ≤ b) (f : X → Y → Prop)
    (hx : Fintype.card X ≤ 2^t) : minCost a b f ≤ t :=
  (Has.exact (S.enumerate (le_refl 1) hx f) ha hb).cost_le

theorem minCost_spec (ha : a ≤ 1) (hb : 0 ≤ b) (f : X → Y → Prop) :
    Has (minCost a b f) a b f := by
  have e : ∃ n, Has n a b f :=
    ⟨_, Has.exact (S.enumerate (le_refl 1) (Nat.lt_two_pow_self (n := Fintype.card X)).le f)
      ha hb⟩
  rw [minCost, dite_eq_left e]
  exact Nat.find_spec e

end Cslib.Communication.Hierarchy.AM
