/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Localized
public import Lifting.AM.WitnessPatterns
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Localizing the zero-test obstruction to a promise

Only the negative cells in the gap hypothesis need soundness or zero-tests.
For the correction alone, regard every cell outside the negative promise as
positive. The correction dominates acceptance on all cells, so averaging
then needs completeness only on the original positive promise.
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

variable {n c : ℕ}

private theorem ambOn_card (N : Word n → Word n → Prop) (A B : Fin (2^c) → Word n → Prop) :
    (ambiguousOn N A B).card ≤ 2^(n+n) := by
  apply card_image_le.trans
  apply (card_le_univ _).trans
  simp [Word, pow_add]

/-- Many distinct witness sets and multiplicities already occur on N.
The bound uses no hypotheses on inputs outside the promise. -/
theorem SeparatorOn.witness_patterns {N : Word n → Word n → Prop}
    (ψ : SeparatorOn (disj n) N d)
    (A : R → Fin (2^c) → Word n → Prop) (B : R → Fin (2^c) → Word n → Prop)
    (hc : ∀ x y, disj n x y → 2/3 ≤ prob (fun r => ∃ i, A r i x ∧ B r i y))
    (hs : ∀ x y, N x y → prob (fun r => ∃ i, A r i x ∧ B r i y) ≤ 1/3) :
    1/4 ≤ prob (fun r =>
      let F := ambiguousOn N (A r) (B r)
      d ≤ c + 16 * (Nat.clog 2 (F.card+1)+1) * (Nat.clog 2 (n+1)+2) + 6 ∧
      d ≤ c + 2 * ((c+1) * (multiplicities F).card) + 6) := by
  apply (ψ.witness_bound A B hc hs).trans
  apply prob_mono
  intro r h
  have hn := empty_notMem_ambiguous (fun x y => ¬ N x y) (A r) (B r)
  refine ⟨(h.pattern_bits hn).trans ?_, h.multiplicity_bits hn⟩
  have ht := testBits_le_log (ambOn_card N (A r) (B r))
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  exact (Nat.mul_le_mul_left 2 ht).trans_eq (by ring)

end Cslib.Communication.Hierarchy.AM
