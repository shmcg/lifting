/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Probability

/-! # Public coin marginals and the universal disjointness test -/

public section

namespace Cslib.Communication.Hierarchy.AM

open Finset
open scoped Classical

theorem prob_transport {U V : Type} [Fintype U] [Fintype V]
    (e : U ≃ V) (E : V → Prop) : prob (fun u => E (e u)) = prob E := by
  unfold prob
  rw [Fintype.card_congr e]
  congr 2
  exact card_equiv e (by simp)

/-- A single coordinate of a uniform sample of independent tapes is uniform,
even when each coordinate uses its own type of tape. -/
theorem prob_coordinate {ι : Type} [Fintype ι] [DecidableEq ι]
    {R : ι → Type} [∀ i, Fintype (R i)] [∀ i, Nonempty (R i)]
    (i : ι) (E : R i → Prop) :
    prob (fun r : ∀ j, R j => E (r i)) = prob E := by
  let T := ∀ j : { j // j ≠ i }, R j
  exact (prob_transport (Equiv.piSplitAt i R) (fun p => E p.1)).trans
    (prob_prod_left (T := T) E)

/-- A union of rectangles rejects exactly when the two local lists of
membership bits are disjoint. -/
theorem disj_of_union {X Y : Type} {t : ℕ} {f : X → Y → Prop} (h : S 1 t f) :
    ∃ a : X → Word (2^t), ∃ b : Y → Word (2^t),
      ∀ x y, ¬ f x y ↔ disj (2^t) (a x) (b y) := by
  rw [S] at h
  obtain ⟨rect, hrect, he⟩ := h
  simp only [S] at hrect
  choose a b hab using hrect
  refine ⟨fun x i => decide (a i x), fun y i => decide (b i y), fun x y => ?_⟩
  simp only [disj, decide_eq_true_eq, he, branch, ite_true, hab, not_exists]

end Cslib.Communication.Hierarchy.AM
