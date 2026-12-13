/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import Lifting.SoS.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourier tail of a weighted Gram representation

The mask places the Fourier coefficient at the symmetric difference of the two
Gram indices. The multiplicity of this difference is bounded by the autocorrelation
of the weights at the empty set. Parseval then pays only once for the mask energy.
-/

public section

namespace Cslib.Communication.SoS

open Finset Cslib.BitString
open scoped BigOperators symmDiff

variable {n k : ℕ}

-- Symmetric difference with a fixed set permutes all subsets.
private theorem mask_sum (S : Finset (Fin n)) (B : Finset (Fin n) → ℝ) :
    ∑ T, B (S ∆ T) = ∑ T, B T :=
  Equiv.sum_comp ((symmDiff_right_involutive S).toPerm _) B

private theorem mask_energy (A B : Finset (Fin n) → ℝ) :
    (∑ S, ∑ T, A S * A T * B (S ∆ T) ^ 2) ≤ (∑ S, A S ^ 2) * ∑ D, B D ^ 2 := by
  have h : (∑ S, ∑ T, A S ^ 2 * B (S ∆ T) ^ 2) = (∑ S, A S ^ 2) * ∑ D, B D ^ 2 := by
    rw [sum_mul]
    refine sum_congr rfl fun S _ => ?_
    rw [← mul_sum, mask_sum S (fun D => B D ^ 2)]
  have h' : (∑ S, ∑ T, A T ^ 2 * B (S ∆ T) ^ 2) = (∑ S, A S ^ 2) * ∑ D, B D ^ 2 := by
    rw [sum_comm]
    simpa only [symmDiff_comm] using h
  calc
    _ ≤ ∑ S, ∑ T, (A S ^ 2 * B (S ∆ T) ^ 2 + A T ^ 2 * B (S ∆ T) ^ 2) / 2 := by
      refine sum_le_sum fun S _ => sum_le_sum fun T _ => ?_
      rw [← add_mul, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (A S - A T)]) (sq_nonneg _)
    _ = _ := by
      simp only [← sum_div, sum_add_distrib]
      rw [h, h']
      ring

private theorem weight_sum (n : ℕ) (w t : ℝ) :
    (∑ S : Finset (Fin n), ((t / w ^ 2) ^ S.card) ^ 2) = (1 + t ^ 2 / w ^ 4) ^ n := by
  have hp := Fintype.prod_add (fun _ : Fin n => t ^ 2 / w ^ 4) (fun _ => (1 : ℝ))
  simp only [prod_const, card_univ, Fintype.card_fin, one_pow, mul_one] at hp
  rw [add_comm, hp]
  refine sum_congr rfl fun S _ => ?_
  rw [← pow_mul, Nat.mul_comm, pow_mul, div_pow, ← pow_mul]

private theorem weight_le {a b : ℕ} {w t : ℝ} (hw : 1 ≤ w) (ht : 1 ≤ t) (x : ℝ) :
    (if a < k ∧ b < k then 0 else (1 / w) ^ a * (1 / w) ^ b * x) ^ 2 ≤
    (1 / t) ^ k * ((t / w ^ 2) ^ a * (t / w ^ 2) ^ b * x ^ 2) := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hw' : 0 < w := zero_lt_one.trans_le hw
  split
  · rw [zero_pow (by decide : 2 ≠ 0)]
    positivity
  next h =>
    have htw : 1 / t * (t / w ^ 2) = (1 / w) ^ 2 := by field_simp
    calc
      _ = (1 / t) ^ (a + b) * ((t / w ^ 2) ^ a * (t / w ^ 2) ^ b * x ^ 2) := by
        rw [← pow_add, ← pow_add, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, ← htw,
          mul_pow, mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_of_le_one (by positivity)
          ((div_le_iff₀ ht').mpr (by simpa using ht)) (by omega)

/-- Sum of squared mask coefficients against all discarded Gram entries.
Each Gram index S carries the reciprocal of `w ^ S.card`. -/
theorem tail_bound (g : (Fin n → Bool) → ℝ) (w t : ℝ) (hw : 1 ≤ w) (ht : 1 ≤ t) :
    (∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
      (if S.card < k ∧ T.card < k then 0 else
        (1 / w) ^ S.card * (1 / w) ^ T.card * fourierCoeff g (S ∆ T)) ^ 2) ≤
      ((1 / t) ^ k * (1 + t ^ 2 / w ^ 4) ^ n) * (𝔼 b, (g b) ^ 2) := by
  have h := mask_energy (fun S : Finset (Fin n) => (t / w ^ 2) ^ S.card) (fourierCoeff g)
  rw [weight_sum, ← expect_sq_eq_sum_fourierCoeff_sq] at h
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  simp only [mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => weight_le hw ht _

/-- At the specified number of addresses, choosing the auxiliary parameter four
gives exponential decay in squared error. -/
theorem tail_factor_le {m : ℕ} (w : ℝ) (hw : w ^ 4 = 2 * (m : ℝ) + 1)
    (h : 16 * n ≤ m * k) :
    (1 / 4 : ℝ) ^ k * (1 + 4 ^ 2 / w ^ 4) ^ n ≤ (1 / 2 : ℝ) ^ k := by
  have he : Real.exp (1 / 2) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have hx : (n : ℝ) * (4 ^ 2 / w ^ 4) ≤ (k : ℝ) * (1 / 2) := by
    rw [hw, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h' : 16 * (n : ℝ) ≤ (m : ℝ) * k := by exact_mod_cast h
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  calc
    _ ≤ (1 / 4 : ℝ) ^ k * Real.exp (4 ^ 2 / w ^ 4) ^ n := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ (1 / 4 : ℝ) ^ k * Real.exp (1 / 2) ^ k := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (by positivity)
    _ ≤ (1 / 4 : ℝ) ^ k * 2 ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le he _) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

end Cslib.Communication.SoS
