/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.LayerBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed moments of the overlap functional -/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM.Spectral

/-- Prescribing i matches and j mismatches when there are a matches in m positions
gives the probability of the corresponding sample without replacement. -/
theorem LayerEval.mixed {m a : ℕ} {L : (ℝ → ℝ) →ₗ[ℝ] ℝ}
    (h : LayerEval m a L) (ha : a ≤ m) (i j : ℕ) (hij : i+j ≤ m) :
    L (fun p => p^i * (1-p)^j) =
      ((a.descFactorial i : ℝ) * ((m-a).descFactorial j : ℝ)) / m.descFactorial (i+j) := by
  induction j generalizing i with
  | zero =>
    simp only [pow_zero, mul_one, Nat.add_zero, Nat.descFactorial_zero, Nat.cast_one]
    rw [h i hij, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_mul]
    exact (mul_div_mul_left _ _ (show (i.factorial : ℝ) ≠ 0 by
      exact_mod_cast (Nat.factorial_pos i).ne')).symm
  | succ j ih =>
    have he : (fun p : ℝ => p^i * (1-p)^(j+1)) =
        (fun p : ℝ => p^i * (1-p)^j) - (fun p : ℝ => p^(i+1) * (1-p)^j) := by
      ext p
      rw [Pi.sub_apply, pow_succ, pow_succ]
      ring
    rw [he, map_sub, ih i (by omega), ih (i+1) (by omega),
      show i+1+j = i+j+1 by omega, ← Nat.add_assoc,
      Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
    by_cases hi : i ≤ a
    · by_cases hj : j ≤ m-a
      · have hp : (0 : ℝ) < (m.descFactorial (i+j) : ℝ) := by
          exact_mod_cast Nat.descFactorial_pos.mpr (by omega : i+j ≤ m)
        have hd : (0 : ℝ) < ((m - (i+j) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < m - (i+j))
        simp only [Nat.cast_mul]
        field_simp
        rw [Nat.cast_sub (by omega : i+j ≤ m), Nat.cast_sub hi,
          Nat.cast_sub hj, Nat.cast_sub ha, Nat.cast_add]
        ring
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hj)]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hi)]

end Cslib.Communication.Hierarchy.AM.Spectral
