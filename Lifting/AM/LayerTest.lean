/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.LayerBasic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A signed test supported on selected intersection sizes

A linear combination of Bernstein coefficients extracts a signed sum over
layers of fixed overlap. Cancellation in the binomial basis kills the low
powers of the centered eigenvalue. The higher powers decay on each layer.
-/

@[expose] public noncomputable section
namespace Cslib.Communication.Hierarchy.AM.Spectral

open Finset

variable {I : Type} [Fintype I] {m d : ℕ} {u : I → ℕ} {c : I → ℝ}
  {L : I → (ℝ → ℝ) →ₗ[ℝ] ℝ}

def layerTest (c : I → ℝ) (L : I → (ℝ → ℝ) →ₗ[ℝ] ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, c i • L i

theorem layerTest_apply (f : ℝ → ℝ) : layerTest c L f = ∑ i, c i * L i f := by
  simp [layerTest, LinearMap.sum_apply]

private theorem layer_low (hl : ∀ i, LayerEval m (u i) (L i))
    (hcancel : ∀ j : ℕ, j ≤ 3*(d+2) → ∑ i, c i * ((u i).choose j : ℝ) = 0)
    {k : ℕ} (hk : k ≤ m) (hsmall : k ≤ 3*(d+2)) :
    layerTest c L (fun p => eig p ^ k) = 0 := by
  have hzero (j : ℕ) (hj : j ≤ k) : layerTest c L (fun p => p^j) = 0 := by
    rw [layerTest_apply]
    simp_rw [fun i => hl i j (hj.trans hk), ← mul_div_assoc]
    simp_rw [div_eq_mul_inv, ← sum_mul, hcancel j (hj.trans hsmall), zero_mul]
  let b (j : ℕ) := (3/2:ℝ)^j * (-1/2)^(k-j) * (k.choose j : ℝ)
  have he : (fun p => eig p ^ k) = ∑ j ∈ range (k+1), b j • (fun p : ℝ => p^j) := by
    ext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b]
    rw [show eig p = p * (3/2) + (-1/2) by unfold eig; ring, add_pow]
    exact sum_congr rfl fun j _ => by rw [mul_pow]; ring
  rw [he, map_sum]
  exact sum_eq_zero fun j hj => by
    rw [map_smul, hzero j (Nat.le_of_lt_succ (mem_range.mp hj)), smul_zero]

theorem layerTest_bound (hl : ∀ i, LayerEval m (u i) (L i))
    (hcancel : ∀ j : ℕ, j ≤ 3*(d+2) → ∑ i, c i * ((u i).choose j : ℝ) = 0)
    (hw : ∑ i, |c i| ≤ 21/10)
    (he : ∀ i (k : ℕ), k ≤ m → |L i (fun p => eig p ^ k)| ≤ (3/4:ℝ)^k)
    (k : ℕ) (hk : k ≤ m) : |layerTest c L (fun p => eig p ^ k)| ≤ 1/2^d := by
  by_cases hs : k ≤ 3*(d+2)
  · rw [layer_low hl hcancel hk hs, abs_zero]
    positivity
  rw [layerTest_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, |c i| * (3/4:ℝ)^k := sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (he i k hk) (abs_nonneg _)
    _ ≤ 21/10 * ((3/4:ℝ)^3)^(d+2) := by
      rw [← sum_mul, ← pow_mul]
      exact mul_le_mul hw (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
        (by positivity) (by norm_num)
    _ ≤ 21/10 * (1/2:ℝ)^(d+2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
    _ ≤ _ := by
      rw [pow_add, one_div, inv_pow, one_div]
      have : 0 ≤ ((2:ℝ)^d)⁻¹ := by positivity
      linarith

/-- Each layer with negative coefficient needs a soundness bound. On
positive layers, nonnegativity suffices except for completeness at zero. -/
theorem layerTest_gap {f : ℝ → ℝ} (hw : ∑ i, |c i| ≤ 21/10)
    (h0 : (∑ i, if u i = 0 then c i else 0) = 1)
    (hz : ∀ i, u i = 0 → 0 ≤ c i)
    (hn : ∀ i, 0 ≤ L i f) (hy : ∀ i, u i = 0 → 5/12 ≤ L i f)
    (hs : ∀ i, c i < 0 → L i f ≤ 1/3) : 1/20 ≤ layerTest c L f := by
  have h (i : I) :
      3/4 * (if u i = 0 then c i else 0) - |c i| / 3 ≤ c i * L i f := by
    by_cases hi : u i = 0
    · rw [ite_eq_left hi, abs_of_nonneg (hz i hi)]
      linarith [mul_le_mul_of_nonneg_left (hy i hi) (hz i hi)]
    rw [ite_eq_right hi]
    rcases lt_or_ge (c i) 0 with hneg|hpos
    · rw [abs_of_neg hneg]
      linarith [mul_le_mul_of_nonpos_left (hs i hneg) hneg.le]
    · rw [abs_of_nonneg hpos]
      linarith [mul_nonneg hpos (hn i)]
  rw [layerTest_apply]
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => h i)
  rw [sum_sub_distrib, ← mul_sum, h0]
  simp_rw [div_eq_mul_inv, ← sum_mul]
  linarith

end Cslib.Communication.Hierarchy.AM.Spectral
