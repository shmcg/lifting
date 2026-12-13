/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.LayerProb
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localization to an exact overlap

Applying a Bernstein coefficient functional to the ternary averages
gives a probability distribution supported on pairs with exactly the
specified number of matches. Bounds on other layers are unnecessary.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM.Spectral

open Finset

variable {m a : ℕ} {L : (ℝ → ℝ) →ₗ[ℝ] ℝ}

/-- The number of coordinates on which the two ternary words agree. -/
def matchCount (x y : Cube m) : ℕ := (univ.filter fun i => x i = y i).card

/-- Apply the coefficient functional to the product-distribution average. -/
def layerAvg (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) : (Cube m → Cube m → ℝ) →ₗ[ℝ] ℝ :=
  L.comp (LinearMap.pi fun p => avg p)

theorem layerAvg_apply (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) (H : Cube m → Cube m → ℝ) :
    layerAvg L H = L (fun p => avg p H) := rfl

private theorem layer_sum (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) (H : Cube m → Cube m → ℝ) :
    layerAvg L H = ∑ x, ∑ y, H x y * L (fun p => joint p x y) := by
  have hf : (fun p => avg p H) = ∑ x, ∑ y, H x y • (fun p => joint p x y) := by
    ext p
    simp only [avg_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  simp only [layerAvg_apply, hf, map_sum, map_smul, smul_eq_mul]

private theorem LayerEval.support (h : LayerEval m a L) (ha : a ≤ m) (x y : Cube m) :
    0 ≤ L (fun p => joint p x y) ∧
    (matchCount x y ≠ a → L (fun p => joint p x y) = 0) := by
  let i := matchCount x y
  let j := (univ.filter fun k => ¬ x k = y k).card
  have hij : i + j = m := by
    unfold i j matchCount
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have he : (fun p => joint p x y) =
      (1 / (3^i * 6^j) : ℝ) • (fun p => p^i * (1-p)^j) := by
    ext p
    unfold joint kernel
    rw [prod_ite (fun _ => p/3) (fun _ => (1-p)/6), prod_const, prod_const,
      Pi.smul_apply, smul_eq_mul]
    change (p/3)^i * ((1-p)/6)^j = _
    rw [div_pow, div_pow]
    ring
  rw [he, map_smul, smul_eq_mul, h.mixed ha i j hij.le]
  constructor
  · positivity
  · intro hne
    rcases lt_or_gt_of_ne (show i ≠ a from hne) with hi | hi
    · simp [Nat.descFactorial_of_lt (show m-a < j by omega)]
    · simp [Nat.descFactorial_of_lt hi]

private theorem LayerEval.constant (h : LayerEval m a L) (b : ℝ) :
    layerAvg L (fun _ _ : Cube m => b) = b := by
  have he : (fun p => avg p (fun _ _ : Cube m => b)) = b • (fun p : ℝ => p^0) := by
    ext p
    simp only [avg_eq, ← sum_mul, joint_total, one_mul, Pi.smul_apply, smul_eq_mul,
      pow_zero, mul_one]
  rw [layerAvg_apply, he, map_smul, h 0 (Nat.zero_le m)]
  simp

/-- A pointwise lower bound on the target layer bounds its average. -/
theorem LayerEval.lower (h : LayerEval m a L) (ha : a ≤ m)
    {H : Cube m → Cube m → ℝ} {b : ℝ} (hb : ∀ x y, matchCount x y = a → b ≤ H x y) :
    b ≤ layerAvg L H := by
  calc
    b = layerAvg L (fun _ _ : Cube m => b) := (h.constant b).symm
    _ ≤ _ := by
      rw [layer_sum, layer_sum]
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      obtain ⟨hn, hz⟩ := h.support ha x y
      by_cases he : matchCount x y = a
      · exact mul_le_mul_of_nonneg_right (hb x y he) hn
      · simp [hz he]

/-- A pointwise upper bound on the target layer bounds its average. -/
theorem LayerEval.upper (h : LayerEval m a L) (ha : a ≤ m)
    {H : Cube m → Cube m → ℝ} {b : ℝ} (hb : ∀ x y, matchCount x y = a → H x y ≤ b) :
    layerAvg L H ≤ b := by
  have hl := h.lower ha (H := -H) (b := -b) fun x y he => neg_le_neg (hb x y he)
  rwa [map_neg, neg_le_neg_iff] at hl

end Cslib.Communication.Hierarchy.AM.Spectral
