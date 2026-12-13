/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.ZeroTest
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The Möbius zero-test in coefficient form

Collect monomials with equal supports. The weight is then a literal sum of
absolute values, indexed by distinct finite sets of variables.
-/

public section

namespace Cslib.Communication.Hierarchy.AM

open Finset

variable {α : Type} [DecidableEq α]

/-- The supports can be enlarged arbitrarily to put two expansions on the
same set of monomials before adding. -/
theorem Weight.coefficients {P : Finset α → ℝ} {n : ℕ} (hp : Weight P n) :
    ∃ s : Finset (Finset α), ∀ t, s ⊆ t → ∃ a : Finset α → ℝ,
      (∑ B ∈ t, |a B|) ≤ n ∧ ∀ S, P S = ∑ B ∈ t, a B * (if B ⊆ S then 1 else 0) := by
  induction hp with
  | zero => exact ⟨∅, fun t _ => ⟨fun _ => 0, by simp⟩⟩
  | monomial B =>
    refine ⟨{B}, fun t ht => ⟨fun C => if B = C then 1 else 0, ?_, ?_⟩⟩
    · have : B ∈ t := ht (mem_singleton_self _)
      simp [apply_ite abs, this]
    · intro S
      have : B ∈ t := ht (mem_singleton_self _)
      rw [sum_eq_single_of_mem B this]
      · simp
      · intro C _ hC
        simp [Ne.symm hC]
  | neg _ ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s, fun t ht => ?_⟩
    obtain ⟨a, ha, he⟩ := hs t ht
    exact ⟨fun B => -a B, by simpa using ha, by simp only [neg_mul, he, sum_neg_distrib, implies_true]⟩
  | add _ _ ih ih' =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨s', hs'⟩ := ih'
    refine ⟨s ∪ s', fun t ht => ?_⟩
    obtain ⟨a, ha, he⟩ := hs t (union_subset_iff.mp ht).1
    obtain ⟨b, hb, hf⟩ := hs' t (union_subset_iff.mp ht).2
    refine ⟨fun B => a B + b B, ?_, by simp only [he, hf, add_mul, sum_add_distrib, implies_true]⟩
    rw [Nat.cast_add]
    exact (sum_le_sum fun i _ => abs_add_le (a i) (b i)).trans
      (by rw [sum_add_distrib]; exact add_le_add ha hb)
  | mono _ h ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s, fun t ht => ?_⟩
    obtain ⟨a, ha, he⟩ := hs t ht
    exact ⟨a, ha.trans (by exact_mod_cast h), he⟩
  | @smul _ _ r _ h ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s, fun t ht => ?_⟩
    obtain ⟨a, ha, he⟩ := hs t ht
    refine ⟨fun B => r * a B, ?_, by simp only [he, mul_sum, mul_assoc, implies_true]⟩
    apply le_trans _ ha
    exact sum_le_sum fun i _ => (abs_mul r (a i)).le.trans
      (mul_le_of_le_one_left (abs_nonneg _) h)

/-- For any s nonempty sets, a multilinear zero-test of weight at most
2^(8 D (⌈log₂ D⌉+1)), where D = ⌈log₂(s+1)⌉+1. Only the number of sets
appears in the bound. Each monomial B occurs at most once. -/
theorem zero_test_coefficients (F : Finset (Finset α)) (h : ∅ ∉ F) :
    ∃ (t : Finset (Finset α)) (a : Finset α → ℝ),
      (∑ B ∈ t, |a B|) ≤ (2:ℝ) ^ testBits F.card ∧
      (∑ B ∈ t, a B * (if B ⊆ ∅ then 1 else 0)) = 1 ∧
      ∀ A ∈ F, (∑ B ∈ t, a B * (if B ⊆ A then 1 else 0)) = 0 := by
  obtain ⟨P, hp, ho, hf⟩ := zero_test F h
  obtain ⟨s, hs⟩ := hp.coefficients
  obtain ⟨a, ha, he⟩ := hs s (Subset.refl s)
  exact ⟨s, a, by simpa using ha, (he ∅).symm.trans ho,
    fun A hA => (he A).symm.trans (hf _ hA)⟩

end Cslib.Communication.Hierarchy.AM
