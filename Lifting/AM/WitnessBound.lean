/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Localized
public import Lifting.AM.WitnessCorrection
public import Lifting.AM.Probability
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A zero-test lower bound on a constant fraction of public tapes

The separating functional commutes with averaging. Dropping up to one quarter
of the tapes leaves completeness at least 5/12 and cannot increase soundness.
The test on each retained tape may depend arbitrarily on its rectangles.

For a promise, only the negative inputs require soundness. In the correction
step we treat all other inputs as positive. Averaging then uses completeness
only on the original positive inputs.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM

open Finset
open scoped Classical

variable {R X Y ι : Type} [Fintype R] [Nonempty R]
  [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
  {d : ℕ} {f N : X → Y → Prop}

/-- Ambiguous witness sets restricted to the negative promise N. -/
def ambiguousOn (N : X → Y → Prop) (A : ι → X → Prop) (B : ι → Y → Prop) :=
  ambiguous (fun x y => ¬ N x y) A B

theorem mem_ambiguousOn {A : ι → X → Prop} {B : ι → Y → Prop} {L : Finset ι} :
    L ∈ ambiguousOn N A B ↔ ∃ x y, N x y ∧ 2 ≤ (labels A B x y).card ∧ labels A B x y = L := by
  simp [ambiguousOn, ambiguous, and_assoc]

omit [Nonempty R] in
private theorem prob_sum (E : R → Prop) :
    prob E = (∑ r, if E r then (1:ℝ) else 0) / Fintype.card R := by
  simp [prob]

/-- On a quarter of tapes even a test required to vanish only on ambiguous
witness sets from N must have large weight. -/
theorem SeparatorOn.witness_bound (ψ : SeparatorOn f N d)
    (A : R → ι → X → Prop) (B : R → ι → Y → Prop)
    (hc : ∀ x y, f x y → 2/3 ≤ prob (fun r => ∃ i, A r i x ∧ B r i y))
    (hs : ∀ x y, N x y → prob (fun r => ∃ i, A r i x ∧ B r i y) ≤ 1/3) :
    1/4 ≤ prob (fun r => HardFamily d (ambiguousOn N (A r) (B r))) := by
  have hdis (x : X) (y : Y) (hf : f x y) (hN : N x y) : False := by
    linarith [hc x y hf, hs x y hN]
  let φ : Separator (fun x y => ¬ N x y) d :=
    ⟨ψ.eval, ψ.rect, fun H h0 hy hn => ψ.gap H h0
      (fun x y hf => hy x y (hdis x y hf)) (fun x y hN => hn x y (not_not.mpr hN))⟩
  choose G he hn hy hno using fun r => φ.exists_correction (A r) (B r)
  let H : X → Y → ℝ := (Fintype.card R : ℝ)⁻¹ • ∑ r, G r
  have hh (x : X) (y : Y) : H x y = (∑ r, G r x y) / Fintype.card R := by
    simp [H, div_eq_inv_mul]
  have hsmall : ψ.eval H < 1/20 := by
    change φ.eval H < _
    unfold H
    rw [map_smul, smul_eq_mul, map_sum, ← div_eq_inv_mul, div_lt_iff₀ (by positivity)]
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_comm] using
      (sum_lt_sum_of_nonempty univ_nonempty fun r _ => he r)
  by_contra! hbad
  apply hsmall.not_ge
  apply ψ.gap
  · intro x y
    rw [hh]
    exact div_nonneg (sum_nonneg fun r _ => hn r x y) (by positivity)
  · intro x y hf
    let good (r : R) := HardFamily d (ambiguousOn N (A r) (B r))
    have h : prob (fun r => ∃ i, A r i x ∧ B r i y) ≤ H x y + prob good := by
      rw [prob_sum, prob_sum, hh, ← add_div, ← sum_add_distrib]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro r _
      by_cases h : ∃ i, A r i x ∧ B r i y <;>
        by_cases hk : HardFamily d (ambiguous (fun x y => ¬ N x y) (A r) (B r)) <;>
        simpa [h, hk, good, ambiguousOn] using hy r x y
    change prob good < 1/4 at hbad
    linarith [hc x y hf]
  · intro x y hN
    apply le_trans _ (hs x y hN)
    rw [prob_sum, hh]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro r _
    by_cases h : ∃ i, A r i x ∧ B r i y <;> simpa [h] using hno r x y (not_not.mpr hN)

/-- At least one quarter of public tapes force a large coefficient weight
for every zero-test on the ambiguous sets of witnesses on negative inputs. -/
theorem Separator.witness_bound (ψ : Separator f d)
    (A : R → ι → X → Prop) (B : R → ι → Y → Prop)
    (hc : ∀ x y, f x y → 2/3 ≤ prob (fun r => ∃ i, A r i x ∧ B r i y))
    (hs : ∀ x y, ¬ f x y → prob (fun r => ∃ i, A r i x ∧ B r i y) ≤ 1/3) :
    1/4 ≤ prob (fun r => HardFamily d (ambiguous f (A r) (B r))) := by
  let φ : SeparatorOn f (fun x y => ¬ f x y) d := ⟨ψ.eval, ψ.rect, ψ.gap⟩
  simpa only [ambiguousOn, not_not] using φ.witness_bound A B hc hs

/-- Explicit multiplicity obstruction on a single tape. -/
def multiplicities (F : Finset (Finset ι)) : Finset ℕ := F.image Finset.card

private theorem factor_weight (a : ℕ) (ha : 1 ≤ a) :
    Weight (fun L : Finset ι => 1 + (-(a:ℝ)⁻¹) * L.card) (1 + Fintype.card ι) := by
  have h : |(-(a:ℝ)⁻¹)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast ha)
  exact Weight.one.add (Weight.card.smul h)

private theorem factors_weight (T : Finset ℕ) (h : ∀ a ∈ T, 1 ≤ a) :
    Weight (fun L : Finset ι => ∏ a ∈ T, (1 + (-(a:ℝ)⁻¹) * L.card))
      ((1 + Fintype.card ι)^T.card) := by
  induction T using Finset.induction_on with
  | empty => simpa using (Weight.one (α := ι))
  | @insert a T ha ih =>
    rw [card_insert_of_notMem ha, pow_succ']
    simp only [prod_insert ha]
    exact (factor_weight a (h a (mem_insert_self _ _))).mul
      (ih fun b hb => h b (mem_insert_of_mem hb))

/-- A different linear factor kills each distinct nonzero count.
The actual values of the counts are immaterial. -/
theorem HardFamily.multiplicity_bound {F : Finset (Finset ι)} (h : HardFamily d F)
    (hn : ∅ ∉ F) :
    2^d ≤ 20 * (1 + (Fintype.card ι + 1) * ((1 + Fintype.card ι)^(multiplicities F).card)^2) := by
  have hpos (a : ℕ) (ha : a ∈ multiplicities F) : 1 ≤ a := by
    obtain ⟨L, hl, rfl⟩ := mem_image.mp ha
    exact card_pos.mpr (ne_empty_iff_nonempty.mp (by rintro rfl; contradiction))
  have hz (L : Finset ι) (hl : L ∈ F) :
      (∏ a ∈ multiplicities F, (1 + (-(a:ℝ)⁻¹) * L.card)) = 0 := by
    have hm : L.card ∈ multiplicities F := mem_image_of_mem _ hl
    have hne : (L.card:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hpos _ hm)
    apply prod_eq_zero hm
    simp [hne]
  have hh := h _ _ (factors_weight (ι := ι) _ hpos).coeffBound (by simp) hz
  exact_mod_cast hh

end Cslib.Communication.Hierarchy.AM
