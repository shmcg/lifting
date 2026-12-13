/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.CodeRows
public import Lifting.AM.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized local reductions to rectangular Tribes and its complement

We may use the same random tape for every symbol and both candidate bit
values. A first-moment estimate suffices to control the number of bad
positions, and the square-code distance protects all candidate rows at once.
-/

public section

namespace Cslib.Communication.Hierarchy.AM

open Finset
open scoped Classical

variable {R : Type} [Fintype R] [Nonempty R] {L q : ℕ}

private theorem few_bad (hL : 0 < L) (hq : 1 ≤ q)
    (bad : R → Finset (Fin L))
    (h : ∀ i, prob (fun ρ => i ∈ bad ρ) ≤ 2 * (1 / (10000 * (q : ℝ)))) :
    99/100 ≤ prob (fun ρ => 4 * q * (bad ρ).card ≤ L) := by
  have hi (i : Fin L) :
      10000 * q * (univ.filter fun ρ => i ∈ bad ρ).card ≤ 2 * Fintype.card R := by
    have ht := h i
    unfold prob at ht
    rw [← mul_div_assoc, mul_one] at ht
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm] at ht
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    convert ht using 1; congr!
  have hsum : 10000 * q * (∑ ρ, (bad ρ).card) ≤ L * (2 * Fintype.card R) := by
    have hd : (∑ ρ, (bad ρ).card) = ∑ i : Fin L, (univ.filter fun ρ => i ∈ bad ρ).card := by
      simp only [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro ρ _
      rw [← card_filter]
      simp
    rw [hd, mul_sum]
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
      sum_le_sum (s := univ) fun i _ => hi i
  let E := fun ρ => 4 * q * (bad ρ).card ≤ L
  have hcount : L * (univ.filter fun ρ => ¬ E ρ).card ≤ 4 * q * ∑ ρ, (bad ρ).card := by
    rw [card_filter, mul_sum, mul_sum]
    refine sum_le_sum fun ρ _ => ?_
    by_cases hE : E ρ
    · simp [hE]
    · simp only [hE, not_false_eq_true, ite_true, mul_one]
      exact (lt_of_not_ge hE).le
  have hsmall : 100 * (univ.filter fun ρ => ¬ E ρ).card ≤ Fintype.card R := by
    refine Nat.le_of_mul_le_mul_left ?_ hL
    rw [← Nat.mul_assoc, Nat.mul_comm L 100, Nat.mul_assoc]
    rw [Nat.mul_assoc, mul_comm L] at hsum
    rw [Nat.mul_assoc] at hcount
    nlinarith only [hcount, hsum]
  have he : prob (fun ρ => ¬ E ρ) ≤ 1 / 100 := by
    unfold prob
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    have hx := (Nat.cast_le (α := ℝ)).mpr hsmall
    push_cast at hx
    convert hx using 1; congr!
  rw [prob_not] at he
  change 99/100 ≤ prob E
  linarith

open SquareCode in
private theorem good_tests (hL : 0 < L) (hq : 1 ≤ q) (z : Word L)
    (test : R → Fin L → Bool → Prop)
    (herr : ∀ i b, prob (fun ρ => ¬ (test ρ i b ↔ z i ≠ b)) ≤
      1 / (10000 * (q : ℝ))) :
    99/100 ≤ prob (fun ρ => 4 * q * (bad z (test ρ)).card ≤ L) := by
  refine few_bad hL hq (fun ρ => bad z (test ρ)) fun i => ?_
  have hu := prob_exists_le (fun b ρ => ¬ (test ρ i b ↔ z i ≠ b)) (herr i)
  rw [Fintype.card_bool, Nat.cast_ofNat] at hu
  refine le_trans (prob_mono ?_) hu
  intro ρ hi
  exact not_forall.mp (mem_filter.mp hi).2

/-- If a short masked inner product has an accurate AM protocol then both
signs of a much longer masked inner product have randomized local reductions
to a disjoint row. The maps use only public randomness. -/
theorem code_reduction {p q r m u s t : ℕ} (codes : GoodSquares p q)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hs : (2 * p + 10) * r ≤ s)
    (ht : p * r * 2 ^ u ≤ 2 ^ t)
    (h : Has u (1 - 1 / (10000 * (q : ℝ))) (1 / (10000 * (q : ℝ))) (masked m))
    (b : Bool) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R)
      (a d : R → Side (r*m) → Fin (2^(s-4)) → Word (2^t)),
      ∀ x y, prob (fun ρ => (value x y = b ↔
        ¬ tribesRect (2^(s-4)) (2^t) (a ρ x) (d ρ y))) ≥ 99/100 := by
  obtain ⟨L, hlen, ⟨C⟩⟩ := codes r hr
  obtain ⟨Ω, fΩ, nΩ, g, hg, hyes, hno⟩ := h
  have hrows : L + L ≤ s - 4 := by
    rw [Nat.add_mul, Nat.mul_assoc] at hs
    omega
  have hcols := (Nat.mul_le_mul_right (2^u) hlen).trans ht
  choose a d hrow using fun ρ => C.rows hr hrows hcols b (hg ρ)
  refine ⟨Ω, fΩ, nΩ, a, d, ?_⟩
  intro x y
  let test := fun ρ i c => g ρ (C.left i c x) (C.right i y)
  have err (i : Fin L) (c : Bool) :
      prob (fun ρ => ¬ (test ρ i c ↔ C.answers x y i ≠ c)) ≤ 1 / (10000 * (q : ℝ)) := by
    simp only [test, ← C.mismatch]
    by_cases hi : masked m (C.left i c x) (C.right i y)
    · simp only [hi, iff_true, prob_not]
      linarith only [hyes _ _ hi]
    · simp only [hi, iff_false, not_not]
      exact hno _ _ hi
  refine le_trans (good_tests (C.length_pos hr) hq (C.answers x y) test err) (prob_mono ?_)
  intro ρ hρ
  rw [hrow ρ x y, ← C.parity_answers hr x y]
  exact (C.hit_iff hr (C.answers_mem x y) b (test ρ) hρ).symm

end Cslib.Communication.Hierarchy.AM
