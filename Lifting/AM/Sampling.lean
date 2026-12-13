/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Probability
import Mathlib.Tactic.Positivity

/-! # Union bounds with independent outer coins -/

public section

namespace Cslib.Communication.Hierarchy.AM

open scoped Classical
open Finset

variable {R T : Type} [Fintype R] [Fintype T]

theorem prob_fiber_le [Nonempty R] {E : R × T → Prop} {b : ℝ}
    (h : ∀ r, prob (fun t => E (r,t)) ≤ b) : prob E ≤ b := by
  have hsum : (∑ r, prob (fun t => E (r,t))) ≤ (Fintype.card R : ℝ) * b := by
    simpa using sum_le_sum (s := univ) fun r _ => h r
  unfold prob at hsum ⊢
  rw [card_filter, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_comm,
    ← div_div]
  rw [div_le_iff₀ (by positivity), mul_comm]
  simpa only [card_filter, Nat.cast_sum, div_eq_mul_inv, ← sum_mul] using hsum

end Cslib.Communication.Hierarchy.AM
