/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- Adapted for the standalone Lifting package.

public import CslibFrontier.Init
public import Lifting.Index.PromiseBudget
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Parameters for triple restrictions

Both families have size at most `(257/128)^j 256^c`. Retain the exact
one-comparison estimate for cutoffs. For stopping sets the coarser bound
`2^(220c)` suffices. The mask loss is `2^94`, and the square of the private
fraction is at least `2^(-20c)`. Thus `K = 2^(118c)` pays for the mask and
the fourth power of the column density as well.
-/

public section

namespace Cslib.Communication.Lifting

private theorem stopping_count {c m : ℕ}
    (hm : (m : ℝ) ≤ (257 / 128 : ℝ) ^ (210 * c) * 256 ^ c) :
    (m : ℝ) ≤ 2 ^ (220 * c) := by
  rw [pow_mul, ← mul_pow] at hm
  rw [pow_mul]
  refine hm.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  rw [show (210 : ℕ) = 21 * 10 by decide, show (220 : ℕ) = 22 * 10 by decide,
    pow_mul, pow_mul]
  norm_num

private theorem triple_fraction_sq (c : ℕ) :
    ((2 : ℝ) ^ (20 * c))⁻¹ ≤ ((127 / 128 : ℝ) ^ (210 * c) * (1 / 128 : ℝ) ^ c) ^ 2 := by
  rw [pow_mul, ← inv_pow, pow_mul, ← mul_pow, ← pow_mul, Nat.mul_comm c 2, pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [show (210 : ℕ) = 21 * 10 by decide, pow_mul]
  norm_num

/-- The long histories together use at most one quarter of the squared private fraction. -/
theorem triple_long_budget {c : ℕ} (hc : 1 ≤ c) {r : ℝ}
    (hr : r ≤ (257 / 128 : ℝ) ^ (210 * c) * 256 ^ c) :
    4 * r * ((2 : ℝ) ^ (210 * c))⁻¹ ^ (8 / 7 : ℝ) ≤
      ((127 / 128 : ℝ) ^ (210 * c) * (1 / 128 : ℝ) ^ c) ^ 2 := by
  refine long_history_budget (k := 240) hc hr (by norm_num) (by norm_num) (by norm_num) ?_
  rw [show (210 : ℕ) = 21 * 10 by decide, show (240 : ℕ) = 24 * 10 by decide,
    pow_mul, pow_mul, pow_mul]
  norm_num

/-- The small influences also use at most one quarter of the squared private fraction. -/
theorem triple_seed_budget {c m : ℕ} (hc : 1 ≤ c)
    (hm : (m : ℝ) ≤ (257 / 128 : ℝ) ^ (210 * c) * 256 ^ c) :
    4 * (2 : ℝ) ^ (118 * c) * (m : ℝ) * 4096 *
        (((2 : ℝ) ^ (372 * c))⁻¹ ^ 7) ^ (1 / 7 : ℝ) ≤
      ((127 / 128 : ℝ) ^ (210 * c) * (1 / 128 : ℝ) ^ c) ^ 2 := by
  rw [one_div, ← Nat.cast_ofNat (R := ℝ) (n := 7),
    Real.pow_rpow_inv_natCast (by positivity) (by decide)]
  refine le_trans ?_ (triple_fraction_sq c)
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (stopping_count hm) (by positivity)) (by norm_num))
    (by positivity)) ?_
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show (4096 : ℝ) = 2 ^ 12 by norm_num,
    ← pow_add, ← pow_add, ← pow_add, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
    inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The reveal error fits within the product of the two density fourth powers. -/
theorem triple_hit_budget {c : ℕ} (hc : 1 ≤ c) :
    (2 : ℝ) ^ 94 * (((127 / 128 : ℝ) ^ (210 * c) * (1 / 128 : ℝ) ^ c) ^ 2 /
        (2 : ℝ) ^ (118 * c)) ≤
      ((127 / 128 : ℝ) ^ (210 * c) * (1 / 128 : ℝ) ^ c) ^ 4 * (((2 : ℝ) ^ c)⁻¹) ^ 4 := by
  let v := (127 / 128 : ℝ) ^ (210 * c) * (1 / 128 : ℝ) ^ c
  calc
    _ = v ^ 2 * ((2 : ℝ) ^ 94 / 2 ^ (118 * c)) := by
      rw [← mul_div_assoc, mul_comm _ (v ^ 2), mul_div_assoc]
    _ ≤ v ^ 2 * (((2 : ℝ) ^ (20 * c))⁻¹ * (((2 : ℝ) ^ c)⁻¹) ^ 4) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [inv_pow, ← mul_inv, ← pow_mul, ← pow_add, div_le_iff₀ (by positivity),
        inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ v ^ 2 * (v ^ 2 * (((2 : ℝ) ^ c)⁻¹) ^ 4) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (triple_fraction_sq c) (by positivity)) (sq_nonneg _)
    _ = _ := by rw [← mul_assoc, ← pow_add]

/-- The inverse influence threshold costs 2604 bits per comparison. The count
of tests adds 220, and the energy and list factors cost at most nine more. -/
theorem triple_list_budget {c d m : ℕ} (hc : 1 ≤ c)
    (hm : (m : ℝ) ≤ (257 / 128 : ℝ) ^ (210 * c) * 256 ^ c)
    (hd : (d : ℝ) * (((2 : ℝ) ^ (372 * c))⁻¹) ^ 7 ≤ 64 * (m : ℝ)) :
    Nat.clog 2 (d * 3 + 1) ≤ 2833 * c := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  change d * 3 < 2 ^ (2833 * c)
  refine lt_of_le_of_lt (Nat.mul_le_mul_left d (by decide : 3 ≤ 4)) ?_
  rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hd
  have h : (d : ℝ) * 4 < 2 ^ (2833 * c) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hd (by norm_num)) ?_
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (stopping_count hm) (by norm_num)) (by positivity))
      (by norm_num)) ?_
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show (64 : ℝ) = 2 ^ 6 by norm_num,
      ← pow_add, ← pow_add, ← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  exact_mod_cast h

end Cslib.Communication.Lifting
