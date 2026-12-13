/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.WitnessWeight
public import Lifting.AM.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turning a zero-test into an acceptance bound

For one fixed public tape, let M be the number of accepting witnesses.
If P vanishes on the ambiguous sets of labels on negative inputs and P(∅) = 1,
then 1 + (M−1) P² dominates acceptance and agrees with it on every negative
input. Substituting the rectangle indicators costs at most
1 + (K+1) wt(P)² in coefficient weight.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM

open Finset
open scoped Classical

variable {ι X Y : Type} [DecidableEq ι] [Fintype ι] [Fintype X] [Fintype Y]

/-- Distinct ambiguous sets of accepting labels seen on negative inputs. -/
def ambiguous (f : X → Y → Prop) (A : ι → X → Prop) (B : ι → Y → Prop) :
    Finset (Finset ι) :=
  ((univ : Finset (X × Y)).filter fun z =>
    ¬ f z.1 z.2 ∧ 2 ≤ (labels A B z.1 z.2).card).image fun z => labels A B z.1 z.2

theorem empty_notMem_ambiguous (f : X → Y → Prop) (A : ι → X → Prop)
    (B : ι → Y → Prop) : ∅ ∉ ambiguous f A B := by
  intro h
  obtain ⟨z, hz, he⟩ := mem_image.mp h
  have h2 := (mem_filter.mp hz).2.2
  simp [he] at h2

/-- A lower bound for *every* real zero-test, in the normalization
of the separator (rectangle bound 2⁻ᵈ and gap 1/20). -/
def HardFamily (d : ℕ) (F : Finset (Finset ι)) : Prop :=
  ∀ (P : Finset ι → ℝ) (w : ℝ), CoeffBound P w → P ∅ = 1 →
    (∀ L ∈ F, P L = 0) →
    (2:ℝ)^d ≤ 20 * (1 + ((Fintype.card ι:ℝ) + 1) * w^2)

/-- The polynomial upper bound on acceptance. -/
def correction (P : Finset ι → ℝ) (L : Finset ι) : ℝ :=
  1 + (L.card - (1:ℝ)) * P L ^ 2

variable {P : Finset ι → ℝ} {w : ℝ}

omit [DecidableEq ι] [Fintype ι] in
theorem correction_empty (h : P ∅ = 1) : correction P ∅ = 0 := by
  simp [correction, h]

omit [DecidableEq ι] [Fintype ι] in
theorem correction_ge_one (L : Finset ι) (h : L.Nonempty) : 1 ≤ correction P L := by
  have hm : (1:ℝ) ≤ L.card := by exact_mod_cast card_pos.mpr h
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg _))

omit [DecidableEq ι] [Fintype ι] in
theorem correction_nonneg (h : P ∅ = 1) (L : Finset ι) : 0 ≤ correction P L := by
  rcases L.eq_empty_or_nonempty with rfl | hl
  · exact (correction_empty h).ge
  · exact zero_le_one.trans (correction_ge_one L hl)

variable {A : ι → X → Prop} {B : ι → Y → Prop} {f : X → Y → Prop}

theorem correction_no (h : P ∅ = 1) (hz : ∀ L ∈ ambiguous f A B, P L = 0)
    (x : X) (y : Y) (hf : ¬ f x y) :
    correction P (labels A B x y) = if ∃ i, A i x ∧ B i y then 1 else 0 := by
  let L := labels A B x y
  by_cases he : ∃ i, A i x ∧ B i y
  · rw [ite_eq_left he]
    have hl : 0 < L.card := card_pos.mpr ((labels_nonempty _ _ _ _).mpr he)
    by_cases h1 : L.card = 1
    · change correction P L = 1
      simp [correction, h1]
    · have hm : L ∈ ambiguous f A B := by
        exact mem_image.mpr ⟨(x,y), mem_filter.mpr ⟨mem_univ _, hf, show 2 ≤ L.card by omega⟩, rfl⟩
      change correction P L = 1
      simp [correction, hz L hm]
  · have h0 := not_nonempty_iff_eq_empty.mp (mt (labels_nonempty A B x y).mp he)
    rw [h0, ite_eq_right he, correction_empty h]

theorem Weight.card : Weight (fun L : Finset ι => (L.card : ℝ)) (Fintype.card ι) := by
  have hw := Weight.sum (P := fun i L => if i ∈ L then (1:ℝ) else 0) (univ : Finset ι)
    (fun i _ => Weight.var i)
  simpa using hw

theorem CoeffBound.correction (hp : CoeffBound P w) :
    CoeffBound (AM.correction P) (1 + ((Fintype.card ι:ℝ) + 1) * w^2) := by
  have hc := (Weight.card (ι := ι)).add Weight.one.neg
  have ha := (Weight.one (α := ι)).coeffBound.add (hc.coeffBound.mul (hp.mul hp))
  unfold AM.correction
  simpa only [sub_eq_add_neg, sq, Nat.cast_add, Nat.cast_one] using ha

/-- Keep the correction on tapes with a cheap zero-test and use zero on the rest. -/
theorem Separator.exists_correction {d : ℕ} (ψ : Separator f d)
    (A : ι → X → Prop) (B : ι → Y → Prop) :
    ∃ H : X → Y → ℝ, ψ.eval H < 1/20 ∧ (∀ x y, 0 ≤ H x y) ∧
      (∀ x y, (if ∃ i, A i x ∧ B i y then (1:ℝ) else 0) ≤
        H x y + (if HardFamily d (ambiguous f A B) then 1 else 0)) ∧
      (∀ x y, ¬ f x y → H x y ≤ if ∃ i, A i x ∧ B i y then 1 else 0) := by
  by_cases hh : HardFamily d (ambiguous f A B)
  · exact ⟨0, by rw [map_zero]; norm_num, fun _ _ => le_rfl,
      fun _ _ => by rw [ite_eq_left hh]; simp only [Pi.zero_apply]; split <;> norm_num,
      fun _ _ _ => by simp only [Pi.zero_apply]; split <;> norm_num⟩
  have hbad := hh
  unfold HardFamily at hbad
  push Not at hbad
  obtain ⟨P, w, hwt, hp, hz, hlt⟩ := hbad
  refine ⟨fun x y => correction P (labels A B x y), ?_, fun _ _ => correction_nonneg hp _,
    ?_, fun x y hf => (correction_no hp hz x y hf).le⟩
  · apply (le_abs_self _).trans_lt
    apply (hwt.correction.labels_le ψ A B).trans_lt
    rw [← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · intro x y
    rw [ite_eq_right hh, add_zero]
    split
    · next h => exact correction_ge_one _ ((labels_nonempty _ _ _ _).mpr h)
    · exact correction_nonneg hp _

end Cslib.Communication.Hierarchy.AM
