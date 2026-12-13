/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.LayerProb
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Spectral decay at a fixed overlap

The eigenvalue is the signed combination p − (1−p)/2. The mixed moments
of the fixed layer are nonnegative, so the magnitude of its k-th moment is bounded
by the moment of p + (1−p)/2. Expanding again and using the monomial
moments of the layer gives geometric decay for overlap at most m/2.
-/

public section

namespace Cslib.Communication.Hierarchy.AM.Spectral

open Finset

variable {m a : ℕ} {L : (ℝ → ℝ) →ₗ[ℝ] ℝ}

private theorem choose_half {i : ℕ} (ha : 2*a ≤ m) (hi : i ≤ m) :
    (a.choose i : ℝ) / m.choose i ≤ (1/2 : ℝ)^i := by
  have aux (j : ℕ) : 2 ^ j * a.descFactorial j ≤ m.descFactorial j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ', mul_mul_mul_comm]
      exact Nat.mul_le_mul (by omega) ih
  have hc : 2^i * a.choose i ≤ m.choose i := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos i)
    rw [mul_left_comm, ← Nat.descFactorial_eq_factorial_mul_choose,
      ← Nat.descFactorial_eq_factorial_mul_choose]
    exact aux i
  have hp := Nat.choose_pos hi
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast hc

private theorem eval_binom (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) (g : ℝ → ℝ) (u v : ℝ) (k : ℕ) :
    L (fun p => (u*p + v*g p)^k) =
      ∑ i ∈ range (k+1), (u^i * v^(k-i) * (k.choose i : ℝ)) *
        L (fun p => p^i * (g p)^(k-i)) := by
  have he : (fun p => (u*p + v*g p)^k) =
      ∑ i ∈ range (k+1), (u^i * v^(k-i) * (k.choose i : ℝ)) •
        (fun p : ℝ => p^i * (g p)^(k-i)) := by
    funext p
    rw [add_pow, Finset.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    ring
  rw [he, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- For overlap at most half, each degree k eigenvalue on the layer is
bounded by (3/4)^k. -/
theorem LayerEval.eig_bound (h : LayerEval m a L) (ha : 2*a ≤ m) (k : ℕ) (hk : k ≤ m) :
    |L (fun p => eig p ^ k)| ≤ (3/4:ℝ)^k := by
  have he (p : ℝ) : eig p = 1*p + (-1/2)*(1-p) := by unfold eig; ring
  have he' (p : ℝ) : 1*p + (1/2)*(1-p) = (1/2)*p + (1/2)*1 := by ring
  calc
    _ ≤ L (fun p => (1*p + (1/2)*(1-p))^k) := by
      simp only [he]
      rw [eval_binom L (fun p => 1-p) 1 (-1/2), eval_binom L (fun p => 1-p) 1 (1/2)]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have hm : 0 ≤ L (fun p => p^i * (1-p)^(k-i)) := by
        rw [h.mixed (by omega : a ≤ m) i (k-i) (by omega)]
        positivity
      rw [abs_mul, abs_of_nonneg hm]
      norm_num [abs_mul, abs_pow, abs_div]
    _ = L (fun p => ((1/2)*p + (1/2)*1)^k) := by simp only [he']
    _ ≤ ((1/2:ℝ)*(1/2) + 1/2)^k := by
      rw [eval_binom L (fun _ => 1) (1/2) (1/2), add_pow]
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have him : i ≤ m := by omega
      simp only [one_pow, mul_one, h i him]
      apply (mul_le_mul_of_nonneg_left (choose_half ha him) (by positivity)).trans
      rw [mul_pow]
      exact le_of_eq (by ring)
    _ = _ := by norm_num

end Cslib.Communication.Hierarchy.AM.Spectral
