/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Growth at a prescribed block count

If q(m) dominates √m and r(m) ≥ 1 eventually, then
q(r(m)m)² / (r(m) q(m)²) must come arbitrarily close to one from below
or exceed it, infinitely often. The block count can depend on q(m).
-/

public section

namespace Cslib.Communication.Hierarchy.AM

open Filter

theorem budget_tendsto {p : ℕ → ℕ} {C : ℕ}
    (hlo : ∀ᶠ m in atTop, m ≤ C * (p m + 1)^2) : Tendsto (fun m => p m + 1) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hlo, eventually_gt_atTop (C*b^2)] with m hl hm
  by_contra! h
  exact hm.not_ge (hl.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left h.le 2)))

/-- A uniform contraction would improve the lower bound unboundedly,
with the threshold on m unchanged. -/
theorem growth_step {p r : ℕ → ℕ} {C : ℕ} (A : ℕ) (hA : 1 ≤ A)
    (hlo : ∀ᶠ m in atTop, m ≤ C * (p m + 1)^2) (hr : ∀ᶠ m in atTop, 1 ≤ r m)
    (P : ℕ → Prop) (he : ∀ᶠ m in atTop, P m) :
    ∃ m, P m ∧ A * r m * (p m + 1)^2 ≤ (A+1) * (p (r m * m) + 1)^2 := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    (hlo.and (hr.and he)))
  by_contra! h
  have improve (j : ℕ) : ∀ m ≥ M, (A + j) * m ≤ A * C * (p m + 1)^2 := by
    induction j with
    | zero =>
      intro m hm
      rw [Nat.add_zero, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (hM m hm).2.1
    | succ j ih =>
      intro m hm
      have hs := (hM m hm).2.2.1
      have hbig := hm.trans (Nat.le_mul_of_pos_left _ hs)
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hA hs)
      calc
        A * r m * ((A + (j + 1)) * m) ≤ A * r m * ((A + (j + 1)) * m) + j * r m * m :=
          Nat.le_add_right _ _
        _ = (A + 1) * ((A + j) * (r m * m)) := by ring
        _ ≤ (A + 1) * (A * C * (p (r m * m) + 1)^2) := Nat.mul_le_mul_left _ (ih _ hbig)
        _ = A * C * ((A + 1) * (p (r m * m) + 1)^2) := by ring
        _ ≤ A * C * (A * r m * (p m + 1)^2) :=
          Nat.mul_le_mul_left _ (h m (hM m hm).2.2.2).le
        _ = A * r m * (A * C * (p m + 1)^2) := by ring
  let j := A * C * (p M + 1)^2
  have : A + j ≤ j := (Nat.le_mul_of_pos_right _ (hM M le_rfl).1).trans
    (improve j M le_rfl)
  omega

end Cslib.Communication.Hierarchy.AM
