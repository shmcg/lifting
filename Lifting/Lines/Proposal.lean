/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Basic

/-!
# Counting changes by pairing proposals

For each state and each direction there are several auxiliary choices.
An involution pairs proposals so that at least one end of every valid
proposal witnesses a change. Counting both ends loses only a factor two.
-/

public section

namespace Cslib.Communication.Lifting.Lines

open Finset

theorem proposal_count {S I C : Type} [Fintype S] [Fintype I] [Fintype C]
    [Nonempty S] [Nonempty C] (k : ℕ)
    (valid : S → I × C → Prop) [∀ s, DecidablePred (valid s)]
    (step : S × (I × C) → S × (I × C)) (hstep : Function.Involutive step)
    (mass : ∀ s, Fintype.card (I × C) ≤ k * (univ.filter (valid s)).card)
    (change : S → I → Prop) [∀ s, DecidablePred (change s)]
    (hchange : ∀ s u, valid s u → change s u.1 ∨ change (step (s,u)).1 (step (s,u)).2.1) :
    ∃ s, Fintype.card I ≤ (k * 2) * (univ.filter (change s)).card := by
  let A (p : S × (I × C)) : ℕ := if valid p.1 p.2 then 1 else 0
  let B (p : S × (I × C)) : ℕ := if change p.1 p.2.1 then 1 else 0
  have h : ∑ p, A p ≤ ∑ p, (B p + B (step p)) := by
    refine sum_le_sum fun ⟨s,u⟩ _ => ?_
    simp only [A, B]
    split
    · next h =>
      rcases hchange s u h with h1 | h1 <;> simp [h1]
    · exact Nat.zero_le _
  have he : ∑ p, B (step p) = ∑ p, B p := Equiv.sum_comp (hstep.toPerm step) B
  rw [sum_add_distrib, he, ← two_mul] at h
  rw [Fintype.sum_prod_type A, Fintype.sum_prod_type B] at h
  have hB (s : S) : ∑ u, B (s,u) = (univ.filter (change s)).card * Fintype.card C := by
    rw [Fintype.sum_prod_type, card_filter, sum_mul]
    exact sum_congr rfl fun i _ => by by_cases hc : change s i <;> simp [B, hc]
  have hA (s : S) : ∑ u, A (s,u) = (univ.filter (valid s)).card := (card_filter _ _).symm
  simp only [hA, hB] at h
  have total : (∑ _s : S, Fintype.card I * Fintype.card C) ≤
      ∑ s, k * 2 * (univ.filter (change s)).card * Fintype.card C := by
    calc
      _ ≤ ∑ s, k * (univ.filter (valid s)).card :=
        sum_le_sum fun s _ => by simpa only [Fintype.card_prod] using mass s
      _ = k * ∑ s, (univ.filter (valid s)).card := (mul_sum _ _ _).symm
      _ ≤ _ := by
        have hm := Nat.mul_le_mul_left k h
        simpa only [mul_sum, mul_assoc] using hm
  by_contra hnone
  apply (not_lt_of_ge total)
  refine sum_lt_sum (fun s _ => ?_) ?_
  · exact Nat.le_of_lt (Nat.mul_lt_mul_of_pos_right
      (lt_of_not_ge (fun hs => hnone ⟨s,hs⟩)) Fintype.card_pos)
  · obtain ⟨s⟩ := ‹Nonempty S›
    exact ⟨s, mem_univ s, Nat.mul_lt_mul_of_pos_right
      (lt_of_not_ge (fun hs => hnone ⟨s,hs⟩)) Fintype.card_pos⟩

theorem proposal {S I C : Type} [Fintype S] [Fintype I] [Fintype C]
    [Nonempty S] [Nonempty C]
    (valid : S → I × C → Prop) [∀ s, DecidablePred (valid s)]
    (step : S × (I × C) → S × (I × C)) (hstep : Function.Involutive step)
    (mass : ∀ s, Fintype.card (I × C) ≤ 4 * (univ.filter (valid s)).card)
    (change : S → I → Prop) [∀ s, DecidablePred (change s)]
    (hchange : ∀ s u, valid s u → change s u.1 ∨ change (step (s,u)).1 (step (s,u)).2.1) :
    ∃ s, Fintype.card I ≤ 8 * (univ.filter (change s)).card :=
  proposal_count 4 valid step hstep mass change hchange

end Cslib.Communication.Lifting.Lines
