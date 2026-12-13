/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Simultaneous linear tests over the ternary field
-/

public section

namespace Cslib.Communication.Hierarchy

open scoped Classical
open Finset

variable {X ι : Type} [Fintype ι]

/-- Translating a linear form at one nonzero coordinate moves every form
vanishing on the word to one that does not vanish. -/
private theorem hash_half (u : ι → ZMod 3) (hu : ∃ i, u i ≠ 0) :
    2 * (∑ l : ι → ZMod 3, if (∑ i, l i * u i) = 0 then 1 else 0 : ℕ) ≤
      Fintype.card (ι → ZMod 3) := by
  obtain ⟨j, hj⟩ := hu
  let shift : ι → ZMod 3 := fun i => if i = j then 1 else 0
  let miss : (ι → ZMod 3) → ℕ := fun l => if (∑ i, l i * u i) = 0 then 1 else 0
  have hsum : (∑ l, miss l) = ∑ l, miss (l + shift) :=
    (Fintype.sum_equiv (Equiv.addRight shift) (fun x => miss (x + shift)) miss (fun _ => rfl)).symm
  change 2 * (∑ l, miss l) ≤ _
  rw [two_mul]
  conv_lhs => rhs; rw [hsum]
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _ : ι → ZMod 3, (1 : ℕ) := by
      refine sum_le_sum fun l _ => ?_
      have hshift : (∑ i, (l + shift) i * u i) = (∑ i, l i * u i) + u j := by
        simp [Pi.add_apply, add_mul, sum_add_distrib, shift, ite_mul]
      simp only [miss, hshift]
      by_cases h : (∑ i, l i * u i) = 0
      · simp [h, hj]
      · simp [h]; split <;> simp
    _ = _ := by simp

/-- On any finite population of nonzero words, one form eliminates at least half. -/
private theorem hash_step (z : X → ι → ZMod 3) (B : Finset X)
    (hB : ∀ x ∈ B, ∃ i, z x i ≠ 0) :
    ∃ l : ι → ZMod 3, 2 * (B.filter fun x => (∑ i, l i * z x i) = 0).card ≤ B.card := by
  have h :
      (∑ l : ι → ZMod 3, 2 * (B.filter fun x => (∑ i, l i * z x i) = 0).card)
        ≤ ∑ _ : ι → ZMod 3, B.card := by
    simp only [card_filter, ← mul_sum]
    rw [sum_comm, mul_sum]
    calc
      _ ≤ ∑ _ ∈ B, Fintype.card (ι → ZMod 3) := sum_le_sum fun x hx =>
        hash_half (z x) (hB x hx)
      _ = _ := by simp [Nat.mul_comm]
  by_contra! hbad
  exact h.not_gt (sum_lt_sum_of_nonempty univ_nonempty fun l _ => hbad l)

/-- For a fixed family of words, some list of `s` ternary linear tests
misses a nonzero word on at most a `2⁻ˢ` fraction of all inputs. -/
theorem exists_hash [Fintype X] (z : X → ι → ZMod 3) (s : ℕ) :
    ∃ L : Fin s → ι → ZMod 3, 2 ^ s *
      (Finset.univ.filter fun x => (∃ i, z x i ≠ 0) ∧ ∀ j, ∑ i, L j i * z x i = 0).card ≤
        Fintype.card X := by
  induction s with
  | zero =>
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul]
    exact card_le_univ _
  | succ s ih =>
    obtain ⟨L, hL⟩ := ih
    let B := Finset.univ.filter fun x => (∃ i, z x i ≠ 0) ∧ ∀ j, ∑ i, L j i * z x i = 0
    obtain ⟨l, hl⟩ := hash_step z B fun _ hx => (mem_filter.mp hx).2.1
    refine ⟨Fin.cons l L, ?_⟩
    have h := (Nat.mul_le_mul_left (2 ^ s) hl).trans hL
    rw [pow_succ, mul_assoc]
    simpa only [B, filter_filter, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
      and_assoc, and_left_comm, and_comm] using h

end Cslib.Communication.Hierarchy
