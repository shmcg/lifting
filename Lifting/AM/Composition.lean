/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Sampling
import Mathlib.Tactic.Linarith

/-! # Composing an AM protocol with a randomized local reduction -/

public section

namespace Cslib.Communication.Hierarchy.AM

variable {R T X Y U V : Type} [Fintype R] [Nonempty R] [Fintype T] [Nonempty T]
  {f : X → Y → Prop} {g : U → V → Prop} {t : ℕ}

/-- Weaken the completeness and soundness guarantees. -/
theorem Has.relax {a b a' b' : ℝ} (h : Has t a b f) (h₁ : a' ≤ a) (h₂ : b ≤ b') :
    Has t a' b' f := by
  obtain ⟨R, i, j, check, hc, hy, hn⟩ := h
  exact ⟨R, i, j, check, hc, fun x y h => h₁.trans (hy x y h),
    fun x y h => (hn x y h).trans h₂⟩

/-- A bound on the conditional probability for every good first sample.
The second sample is fresh. -/
theorem prob_good_le (G : R → Prop) (E : R × T → Prop) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ r, G r → prob (fun u => E (r,u)) ≤ b) :
    prob E ≤ 1 - prob G + b := by
  let A := fun p : R × T => ¬ G p.1
  let B := fun p : R × T => G p.1 ∧ E p
  have hA : prob A = 1 - prob G := (prob_prod_left (T := T) (fun r => ¬ G r)).trans (prob_not G)
  have hB : prob B ≤ b := by
    apply prob_fiber_le
    intro r
    by_cases hr : G r
    · exact le_trans (prob_mono (fun _ hp => hp.2)) (h r hr)
    · simp [B, hr, prob, hb]
  refine (prob_mono (F := fun p => A p ∨ B p) ?_).trans ((prob_or_le A B).trans ?_)
  · exact fun p hp => or_iff_not_imp_left.mpr fun hn => ⟨not_not.mp hn, hp⟩
  · rw [hA]
    exact add_le_add le_rfl hB

/-- Local randomized reductions with agreement at least 99% preserve cost
while changing the two-sided error from one third to at most two fifths. -/
theorem Has.random_pull (h : Has t (2/3) (1/3) g)
    (a : R → X → U) (d : R → Y → V)
    (he : ∀ x y, 99/100 ≤ prob (fun r => (f x y ↔ g (a r x) (d r y)))) :
    Has t (3/5) (2/5) f := by
  obtain ⟨T, i, j, check, hc, hy, hn⟩ := h
  let check' (p : R × T) (x : X) (y : Y) := check p.2 (a p.1 x) (d p.1 y)
  let good (x : X) (y : Y) (r : R) := f x y ↔ g (a r x) (d r y)
  have hgood (x : X) (y : Y) : 1 - prob (good x y) + 1/3 ≤ 2/5 := by
    unfold good
    linarith [he x y]
  refine ⟨R × T, inferInstance, inferInstance, check',
    fun p => (hc p.2).pull (a p.1) (d p.1), ?_, ?_⟩
  · intro x y hxy
    have herr : prob (fun p => ¬ check' p x y) ≤ 2/5 := by
      refine (prob_good_le (good x y) (fun p : R × T => ¬ check' p x y) (by norm_num : (0:ℝ) ≤ 1/3) ?_).trans (hgood x y)
      intro r hr
      rw [prob_not]
      have := hy (a r x) (d r y) (hr.mp hxy)
      simp only [check']
      linarith
    rw [prob_not] at herr
    linarith
  · intro x y hxy
    refine (prob_good_le (good x y) (fun p : R × T => check' p x y) (by norm_num : (0:ℝ) ≤ 1/3) ?_).trans (hgood x y)
    intro r hr
    simp only [check']
    exact hn (a r x) (d r y) (fun h => hxy (hr.mpr h))

end Cslib.Communication.Hierarchy.AM
