/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.ZeroDraw
public import Lifting.AM.ZeroGlobal
import Mathlib.Tactic.Positivity

/-!
# Restricted laws and convex combinations of rectangles

Matching the probability of containing each small set of labels determines
the entire law on any small set, by inclusion–exclusion. For small sets a
common distribution on rectangle families gives a convex representation
directly. For large sets the inclusion probabilities are small enough to
use a separate singleton rectangle for every entry.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM.Marginals

open Finset
open scoped Classical

variable {K : ℕ}

private def pattern (A B S : Finset (Fin K)) : ℝ :=
  if A ⊆ S ∧ Disjoint B S then 1 else 0

private theorem pattern_insert (P : Draw (Finset (Fin K))) (A B : Finset (Fin K))
    (i : Fin K) :
    P.mean (pattern A (insert i B)) =
      P.mean (pattern A B) - P.mean (pattern (insert i A) B) := by
  have step (S : Finset (Fin K)) :
      pattern A (insert i B) S = pattern A B S - pattern (insert i A) B S := by
    by_cases hi : i ∈ S <;> simp [pattern, disjoint_insert_left, insert_subset_iff, hi]
  simp only [Draw.mean, step, mul_sub, sum_sub_distrib]

private theorem pattern_eq {d : ℕ} (P Q : Draw (Finset (Fin K)))
    (h : ∀ U : Finset (Fin K), U.card ≤ d → P.mean (includeAll U) = Q.mean (includeAll U))
    (A B : Finset (Fin K)) (hab : A.card + B.card ≤ d) :
    P.mean (pattern A B) = Q.mean (pattern A B) := by
  induction B using Finset.induction_on generalizing A with
  | empty =>
    simpa [pattern, includeAll, Draw.mean] using h A (by simpa using hab)
  | @insert i B hi ih =>
    rw [card_insert_of_notMem hi] at hab
    have := card_insert_le i A
    rw [pattern_insert, pattern_insert, ih A (by omega), ih (insert i A) (by omega)]

/-- The inclusion probabilities up to degree d determine every marginal
on at most d labels, including all patterns of missing labels. -/
theorem restrict_eq {K d : ℕ} (P Q : Draw (Finset (Fin K)))
    (h : ∀ U : Finset (Fin K), U.card ≤ d → P.mean (includeAll U) = Q.mean (includeAll U))
    (V W : Finset (Fin K)) (hv : V.card ≤ d) :
    P.mean (fun S => if V ∩ S = W then 1 else 0) =
      Q.mean (fun S => if V ∩ S = W then 1 else 0) := by
  by_cases hw : W ⊆ V
  · have eq (S : Finset (Fin K)) : V ∩ S = W ↔ W ⊆ S ∧ Disjoint (V \ W) S := by
      constructor
      · intro he
        subst W
        exact ⟨inter_subset_right, disjoint_left.mpr fun _ hi hi' =>
          (mem_sdiff.mp hi).2 (mem_inter.mpr ⟨(mem_sdiff.mp hi).1, hi'⟩)⟩
      · rintro ⟨ha, hb⟩
        apply Subset.antisymm
        · intro i hi
          obtain ⟨hiV, hiS⟩ := mem_inter.mp hi
          by_contra hiW
          exact disjoint_left.mp hb (mem_sdiff.mpr ⟨hiV, hiW⟩) hiS
        · exact subset_inter hw ha
    have hcard : W.card + (V \ W).card ≤ d := by
      rw [card_sdiff_of_subset hw, Nat.add_sub_of_le (card_le_card hw)]
      exact hv
    simpa only [pattern, Draw.mean, eq] using pattern_eq P Q h W (V \ W) hcard
  · have hn (S : Finset (Fin K)) : V ∩ S ≠ W :=
      fun he => hw (he ▸ inter_subset_left)
    simp [hn, Draw.mean]

/-- A subprobability mixture of rectangle indicators. Any leftover
probability can be put on the empty rectangle. -/
def ConvexRect {n : ℕ} (f : Word n → Word n → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (A B : I → Word n → Prop),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ 1 ∧
      ∀ x y, f x y = ∑ i, w i * (if A i x ∧ B i y then 1 else 0)

/-- Requiring all labels in U to accept amounts to intersecting the
corresponding rectangles for each outcome. -/
theorem convex_small {n K : ℕ} (f : Word n → Word n → ℝ) (U : Finset (Fin K))
    (G : Draw (Family n K))
    (h : ∀ x y, f x y = G.mean (fun g => includeAll U (labels g.1 g.2 x y))) :
    ConvexRect f := by
  refine ⟨G.Ω, G.fin, G.mass, fun i x => ∀ j ∈ U, (G.out i).1 j x,
    fun i y => ∀ j ∈ U, (G.out i).2 j y, G.nonneg, G.total.le, ?_⟩
  intro x y
  rw [h, Draw.mean]
  apply sum_congr rfl
  intro i _
  have he : U ⊆ labels (G.out i).1 (G.out i).2 x y ↔
      (∀ j ∈ U, (G.out i).1 j x) ∧ (∀ j ∈ U, (G.out i).2 j y) := by
    constructor
    · intro hs
      exact ⟨fun _ hj => (mem_filter.mp (hs hj)).2.1, fun _ hj => (mem_filter.mp (hs hj)).2.2⟩
    · rintro ⟨ha, hb⟩ j hj
      exact mem_filter.mpr ⟨mem_univ _, ha j hj, hb j hj⟩
  unfold includeAll
  by_cases hi : U ⊆ labels (G.out i).1 (G.out i).2 x y
  · rw [ite_eq_left hi, ite_eq_left (he.mp hi)]
  · rw [ite_eq_right hi, ite_eq_right (mt he.mpr hi)]

/-- For j at least n, the 4^n singleton rectangle weights sum to at most one. -/
theorem convex_large {n j : ℕ} (f : Word n → Word n → ℝ) (hj : n ≤ j)
    (h : ∀ x y, 0 ≤ f x y ∧ f x y ≤ 1/(8:ℝ)^j) : ConvexRect f := by
  refine ⟨Word n × Word n, inferInstance, fun i => f i.1 i.2, fun i x => i.1 = x,
    fun i y => i.2 = y, fun i => (h _ _).1, ?_, ?_⟩
  · refine (sum_le_card_nsmul _ _ (1 / (8 : ℝ)^j) (fun i _ => (h _ _).2)).trans ?_
    rw [nsmul_eq_mul, mul_one_div, div_le_iff₀ (by positivity), one_mul, card_univ]
    have hpow : Fintype.card (Word n × Word n) ≤ 8 ^ j := by
      simp only [Fintype.card_prod, Word, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        ← mul_pow]
      exact (Nat.pow_le_pow_left (show 2 * 2 ≤ 8 by decide) n).trans
        (Nat.pow_le_pow_right (by decide) hj)
    exact_mod_cast hpow
  · intro x y
    rw [sum_eq_single_of_mem (x, y) (mem_univ _)]
    · simp
    · intro b _ hb
      have hn : ¬(b.1 = x ∧ b.2 = y) := fun he => hb (Prod.ext he.1 he.2)
      simp [hn]

end Cslib.Communication.Hierarchy.AM.Marginals
