/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Padding and error budgets in the small-soundness recursion -/

public section

namespace Cslib.Communication.Hierarchy.AM

private theorem tail_bound {r a b : ℕ} (h : r + a ≤ b) :
    (2:ℝ)^r * (1/2^b) ≤ 1/2^a := by
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

/-- The inner tests fit in the disjointness universe, the true word loses
at most one sixth in completeness, and the union over all words has error
at most the soundness target at the next input length. -/
theorem slack (m r t p h : ℕ) (hm : 1024 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m^2)
    (hrlo : 40 * Nat.clog 2 m ≤ r) (ht : p + 40 * Nat.clog 2 m ≤ t)
    (hh : r + 40 * Nat.clog 2 m ≤ h) :
    r * (4*r) * 2^p ≤ 2^t ∧
    (r:ℝ) * (4*r) * (1/(m:ℝ)^10) ≤ 1/6 ∧
    (2:ℝ)^r * ((1/2:ℝ)^(4*r) + 1/(2:ℝ)^h) ≤ 1/((r*m:ℕ):ℝ)^10 := by
  have hm0 : 0 < m := by omega
  have hr0 : 0 < r := by omega
  have hsmall : r * (4*r) * 6 ≤ m^10 := by
    calc
      _ = 24*r^2 := by ring
      _ ≤ m^6 * (m^2)^2 := Nat.mul_le_mul
        ((show 24 ≤ m by omega).trans (Nat.le_self_pow (by decide) m)) (Nat.pow_le_pow_left hrm _)
      _ = m^10 := by ring
  have hscale : m^40 ≤ 2^(40 * Nat.clog 2 m) := by
    rw [Nat.mul_comm 40, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  refine ⟨?_, ?_, ?_⟩
  · have hbase : r * (4*r) ≤ m^40 :=
      (Nat.le_mul_of_pos_right _ (by decide : 0 < 6)).trans
        (hsmall.trans (Nat.pow_le_pow_right hm0 (by decide)))
    rw [Nat.mul_comm _ (2^p)]
    refine (Nat.mul_le_mul_left _ (hbase.trans hscale)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) ht
  · rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    exact_mod_cast hsmall
  · have hbig : 2*(r*m)^10 ≤ 2^(40 * Nat.clog 2 m) := by
      calc
        _ ≤ m^10 * (m^2*m)^10 := Nat.mul_le_mul
          ((show 2 ≤ m by omega).trans (Nat.le_self_pow (by decide) m))
          (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hrm) _)
        _ = m^40 := by ring
        _ ≤ _ := hscale
    rw [div_pow, one_pow, mul_add]
    refine (add_le_add (tail_bound (by omega : r + 40 * Nat.clog 2 m ≤ 4*r))
      (tail_bound hh)).trans ?_
    rw [← add_div, one_add_one_eq_two,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hbig

end Cslib.Communication.Hierarchy.AM
