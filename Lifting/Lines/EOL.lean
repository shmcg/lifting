/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lifting.Index.Multilinear
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# End of Line on a directed host

An assignment selects a subset of the edges. We follow the degree convention of
Göös and Rubinstein, *Near-Optimal Communication Lower Bounds for Approximate Nash
Equilibria*, §2.1. An isolated vertex is a valid answer. The sum of a unit charge at
the designated start and the net flow into each vertex is a partition of unity.
-/

public section

namespace Cslib.Communication.Lifting.Lines

open Finset

variable {E V : Type} [Fintype E] [DecidableEq V]

/-- Number of selected edges with endpoint `v`. Take `f = src` for the out-degree
and `f = dst` for the in-degree. -/
@[expose] def eolDeg (f : E → V) (z : E → Bool) (v : V) : ℕ :=
  (univ.filter fun e => z e = true ∧ f e = v).card

/-- Find a vertex whose degree pair differs from (0, 1) at the start or (1, 1) elsewhere. -/
@[expose] def eol (src dst : E → V) (s : V) (z : E → Bool) (v : V) : Prop :=
  eolDeg dst z v ≠ (if v = s then 0 else 1) ∨ eolDeg src z v ≠ 1

variable (F : Type*) [Field F]

/-- Degree as a linear combination of edge bits. -/
theorem eolDeg_cast (f : E → V) (z : E → Bool) (v : V) :
    (eolDeg f z v : F) = ∑ e, if f e = v then (if z e then (1 : F) else 0) else 0 := by
  rw [eolDeg, natCast_card_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : f e = v <;> simp [h]

/-- A source charge plus net incoming flow. -/
@[expose] def eolCharge (src dst : E → V) (s : V) (z : E → Bool) (v : V) : F :=
  (if v = s then 1 else 0) + (eolDeg dst z v : F) - (eolDeg src z v : F)

/-- Vertices satisfying both degree requirements have charge zero. -/
theorem eolCharge_zero (src dst : E → V) (s : V) (z : E → Bool) (v : V)
    (hv : ¬ eol src dst s z v) : eolCharge F src dst s z v = 0 := by
  simp only [eol, not_or, not_not] at hv
  rw [eolCharge, hv.1, hv.2]
  split <;> simp

variable [Fintype V]

/-- The edge contributions cancel in pairs, even for loops and parallel edges. -/
theorem sum_eolCharge (src dst : E → V) (s : V) (z : E → Bool) :
    ∑ v, eolCharge F src dst s z v = 1 := by
  have aux (f : E → V) :
      ∑ v, (eolDeg f z v : F) = ∑ e, (if z e then (1 : F) else 0) := by
    simp only [eolDeg_cast]
    rw [sum_comm]
    simp
  simp only [eolCharge, sum_sub_distrib, sum_add_distrib, aux, add_sub_cancel_right]
  simp

/-- Every edge assignment has a valid answer. -/
theorem eol_total (src dst : E → V) (s : V) (z : E → Bool) :
    ∃ v, eol src dst s z v := by
  by_contra! h
  have hsum := sum_eolCharge ℚ src dst s z
  rw [sum_eq_zero (fun v _ => eolCharge_zero ℚ src dst s z v (h v))] at hsum
  exact zero_ne_one hsum

/-- A Boolean multilinear partition of degree at most one over every field. -/
theorem eol_degree_le_one (src dst : E → V) (s : V) :
    ∃ c : V → Finset E → F, (∀ v S, 1 < S.card → c v S = 0) ∧
      (∀ z v, ¬ eol src dst s z v → evalMultilinear (c v) z = 0) ∧
      ∀ z, (∑ v, evalMultilinear (c v) z) = 1 := by
  classical
  let p (f : E → V) (v : V) (S : Finset E) : F :=
    ∑ e, if {e} = S then (if f e = v then 1 else 0) else 0
  let c (v : V) (S : Finset E) : F :=
    (if ∅ = S then (if v = s then 1 else 0) else 0) + p dst v S - p src v S
  have hp (f : E → V) (v : V) (z : E → Bool) :
      evalMultilinear (p f v) z = (eolDeg f z v : F) := by
    simp only [evalMultilinear, p, sum_mul]
    rw [sum_comm, eolDeg_cast]
    refine sum_congr rfl fun e _ => ?_
    simp [ite_mul]
  have hc (v : V) (z : E → Bool) :
      evalMultilinear (c v) z = eolCharge F src dst s z v := by
    unfold eolCharge
    rw [← hp, ← hp]
    simp only [evalMultilinear, c, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
    simp [ite_mul]
  refine ⟨c, ?_, ?_, ?_⟩
  · intro v S hS
    have h₀ : ∅ ≠ S := by rintro rfl; simp at hS
    have h₁ (e : E) : ({e} : Finset E) ≠ S := by rintro rfl; simp at hS
    simp [c, p, h₀, h₁]
  · intro z v hv
    rw [hc]
    exact eolCharge_zero F src dst s z v hv
  · intro z
    simp only [hc]
    exact sum_eolCharge F src dst s z

/-- A degree-zero partition would force some vertex to be valid everywhere. -/
theorem eol_no_degree_zero (src dst : E → V) (s : V)
    (h : ¬ ∃ v, ∀ z, eol src dst s z v) :
    ¬ ∃ c : V → Finset E → F, (∀ v S, 0 < S.card → c v S = 0) ∧
      (∀ z v, ¬ eol src dst s z v → evalMultilinear (c v) z = 0) ∧
      ∀ z, (∑ v, evalMultilinear (c v) z) = 1 := by
  rintro ⟨c, hd, hv, hs⟩
  have hc (v : V) (z : E → Bool) : evalMultilinear (c v) z = c v ∅ := by
    classical
    unfold evalMultilinear
    rw [sum_eq_single ∅]
    · simp
    · intro S _ hS
      rw [hd v S (card_pos.mpr (ne_empty_iff_nonempty.mp hS)), zero_mul]
    · simp
  push Not at h
  have he := hs (fun _ => false)
  rw [sum_eq_zero] at he
  · exact zero_ne_one he
  · intro v _
    obtain ⟨z, hz⟩ := h v
    exact (hc v _).trans ((hc v z).symm.trans (hv z v hz))

end Cslib.Communication.Lifting.Lines
