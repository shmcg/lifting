/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finite public coins, independent trials and conditioning -/

public section

namespace Cslib.Communication.Hierarchy.AM

open scoped Classical
open Finset

variable {R T : Type} [Fintype R] [Fintype T]

theorem prob_nonneg (E : R → Prop) : 0 ≤ prob E := by unfold prob; positivity

theorem prob_le_one [Nonempty R] (E : R → Prop) : prob E ≤ 1 := by
  unfold prob
  rw [div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast card_le_univ _

theorem prob_mono {E F : R → Prop} (h : ∀ r, E r → F r) : prob E ≤ prob F := by
  unfold prob
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (card_le_card fun _ hr => mem_filter.mpr ⟨mem_univ _, h _ (mem_filter.mp hr).2⟩)

theorem prob_not [Nonempty R] (E : R → Prop) : prob (fun r => ¬ E r) = 1 - prob E := by
  rw [eq_sub_iff_add_eq, add_comm]
  unfold prob
  rw [← add_div, ← Nat.cast_add, card_filter_add_card_filter_not, card_univ,
    div_self (by positivity)]

theorem prob_or_le (E F : R → Prop) :
    prob (fun r => E r ∨ F r) ≤ prob E + prob F := by
  unfold prob
  have hor : @filter R (fun r => E r ∨ F r) (fun _ => Classical.propDecidable _) univ = univ.filter E ∪ univ.filter F := by ext; simp
  rw [hor, ← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le _ _)) (by positivity)

theorem prob_and (E : R → Prop) (F : T → Prop) :
    prob (fun p : R × T => E p.1 ∧ F p.2) = prob E * prob F := by
  unfold prob
  have hand : @filter (R × T) (fun p => E p.1 ∧ F p.2) (fun _ => Classical.propDecidable _) univ = univ.filter E ×ˢ univ.filter F := by ext; simp
  rw [hand, card_product, Fintype.card_prod,
    Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

theorem prob_true (R : Type) [Fintype R] [Nonempty R] : prob (fun _ : R => True) = 1 := by
  simp [prob]

theorem prob_prod_left [Nonempty T] (E : R → Prop) :
    prob (fun p : R × T => E p.1) = prob E := by
  simpa only [and_true, prob_true, mul_one] using prob_and E (fun _ : T => True)

theorem prob_prod_right [Nonempty R] (F : T → Prop) :
    prob (fun p : R × T => F p.2) = prob F := by
  simpa only [true_and, prob_true, one_mul] using prob_and (fun _ : R => True) F

theorem prob_exists_le {ι : Type} [Fintype ι] (E : ι → R → Prop) {b : ℝ}
    (h : ∀ i, prob (E i) ≤ b) :
    prob (fun r => ∃ i, E i r) ≤ (Fintype.card ι : ℝ) * b := by
  refine le_trans (b := ∑ i, prob (E i)) ?_ ?_
  · unfold prob
    simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    refine (card_le_card ?_).trans card_biUnion_le
    intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    obtain ⟨i, hi⟩ := hr
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  · simpa using sum_le_sum (s := univ) fun i _ => h i

end Cslib.Communication.Hierarchy.AM
