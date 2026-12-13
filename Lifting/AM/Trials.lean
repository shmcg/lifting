/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Independent trials of a public challenge

Repetitions need be independent only within a single test. The block
reduction uses one sequence of coins for all blocks and all guesses.
-/

public section
namespace Cslib.Communication.Hierarchy.AM

open Finset
open scoped Classical

variable {R : Type} [Fintype R] [Nonempty R]

omit [Nonempty R] in
theorem prob_all (E : R → Prop) (n : ℕ) :
    prob (fun v : Fin n → R => ∀ i, E (v i)) = (prob E)^n := by
  have card (T : Type) [Fintype T] (P : T → Prop) :
      prob P = (Fintype.card {t // P t} : ℝ) / Fintype.card T := by
    rw [Fintype.card_subtype]
    rfl
  rw [card, card R]
  let : DecidablePred (fun v : Fin n → R => ∀ i, E (v i)) := fun _ => Classical.propDecidable _
  have hcard := Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun _ : Fin n => E))
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_pow]
  congr 1
  exact_mod_cast hcard

theorem any_reject (E : R → Prop) (n : ℕ) {δ : ℝ} (h : prob E ≤ δ) :
    prob (fun v : Fin n → R => ¬ ∀ i, ¬ E (v i)) ≤ n*δ := by
  rw [prob_not, prob_all (fun r => ¬ E r), prob_not]
  have h' := one_add_mul_le_pow (by linarith [prob_le_one E] : -2 ≤ -prob E) n
  rw [← sub_eq_add_neg] at h'
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)]

/-- Batch a family of nondeterministic refutations into one Disjointness test. -/
theorem disj_pack {X Y I : Type} [Fintype I] [Nonempty I]
    {g : I → X → Y → Prop} {u n : ℕ} (h : ∀ i, S 1 u (g i))
    (hb : Fintype.card I * 2^u ≤ n) :
    ∃ (a : X → Word n) (b : Y → Word n), ∀ x y,
      disj n (a x) (b y) ↔ ∀ i, ¬g i x y := by
  have h' (i : I) : ∃ (l : Fin (2^u) → X → Prop) (r : Fin (2^u) → Y → Prop),
      ∀ x y, g i x y ↔ ∃ j, l j x ∧ r j y := by
    have hh := h i
    rw [S] at hh
    obtain ⟨rect, hrect, hiff⟩ := hh
    simp only [S] at hrect
    choose l r he using hrect
    refine ⟨l, r, fun x y => ?_⟩
    simp only [hiff, branch, ite_true, he]
  choose l r he using h'
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (I × Fin (2^u)) ≤ Fintype.card (Fin n) by simpa)
  let j := Function.invFun e
  have hj : Function.Surjective j := Function.invFun_surjective e.injective
  refine ⟨fun x k => decide (l (j k).1 (j k).2 x),
    fun y k => decide (r (j k).1 (j k).2 y), fun x y => ?_⟩
  simp only [disj, decide_eq_true_eq, he]
  constructor
  · rintro H i ⟨a, ha⟩
    obtain ⟨k, hk⟩ := hj (i,a)
    exact H k (by simpa only [hk] using ha)
  · exact fun H k hk => H _ ⟨_, hk⟩

end Cslib.Communication.Hierarchy.AM
