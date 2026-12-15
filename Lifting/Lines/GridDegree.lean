/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lifting.Index.Multilinear
public import Lifting.Lines.GridDefs
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# A degree-four partition of unity for the grid

Each retained edge tests four bits. Use the indicator of this local test as a unit flow.
The two endpoint contributions of every edge cancel. The vertex charges vanish
wherever that vertex is not a valid answer.
-/

public section

namespace Cslib.Communication.Lifting.Lines.Grid

open Finset

section Local

variable {ι : Type} [Fintype ι] {F : Type*} [Field F]

private def Rep (d : ℕ) (f : (ι → Bool) → F) : Prop :=
  ∃ c : Finset ι → F, (∀ S, d < S.card → c S = 0) ∧ ∀ z, evalMultilinear c z = f z

private theorem rep_const (d : ℕ) (a : F) : Rep (ι := ι) d (fun _ => a) := by
  classical
  refine ⟨fun S => if ∅ = S then a else 0, ?_, ?_⟩
  · intro S h
    exact ite_eq_right (by rintro rfl; simp at h)
  · intro z
    simp [evalMultilinear, ite_mul]

private theorem Rep.weaken {d d' : ℕ} {f : (ι → Bool) → F}
    (hf : Rep d f) (h : d ≤ d') : Rep d' f := by
  obtain ⟨c, hd, hc⟩ := hf
  exact ⟨c, fun S hs => hd S (h.trans_lt hs), hc⟩

private theorem Rep.add {d : ℕ} {f g : (ι → Bool) → F}
    (hf : Rep d f) (hg : Rep d g) : Rep d (fun z => f z + g z) := by
  obtain ⟨c, hd, hc⟩ := hf
  obtain ⟨b, hd', hb⟩ := hg
  refine ⟨fun S => c S + b S, fun S h => by simp [hd S h, hd' S h], fun z => ?_⟩
  dsimp only
  rw [← hc, ← hb]
  simp only [evalMultilinear, add_mul, sum_add_distrib]

private theorem Rep.sub {d : ℕ} {f g : (ι → Bool) → F}
    (hf : Rep d f) (hg : Rep d g) : Rep d (fun z => f z - g z) := by
  obtain ⟨c, hd, hc⟩ := hf
  obtain ⟨b, hd', hb⟩ := hg
  refine ⟨fun S => c S - b S, fun S h => by simp [hd S h, hd' S h], fun z => ?_⟩
  dsimp only
  rw [← hc, ← hb]
  simp only [evalMultilinear, sub_mul, sum_sub_distrib]

private theorem rep_sum {d : ℕ} {V : Type} [Fintype V] {f : V → (ι → Bool) → F}
    (h : ∀ v, Rep d (f v)) : Rep d (fun z => ∑ v, f v z) := by
  classical
  unfold Rep at h
  choose c hd hc using h
  refine ⟨fun S => ∑ v, c v S, fun S hS => sum_eq_zero fun v _ => hd v S hS, fun z => ?_⟩
  simp only [evalMultilinear, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => hc v z

/-- Multiplication by a Boolean variable increases the degree by at most one. -/
private theorem Rep.bit {d : ℕ} {f : (ι → Bool) → F}
    (hf : Rep d f) (i : ι) : Rep (d+1) (fun z => if z i then f z else 0) := by
  classical
  obtain ⟨c, hd, hc⟩ := hf
  refine ⟨fun S => ∑ T : Finset ι, if insert i T = S then c T else 0, ?_, fun z => ?_⟩
  · intro S h
    refine sum_eq_zero fun T _ => ?_
    split
    · subst S
      exact hd T (by have := card_insert_le i T; omega)
    · rfl
  dsimp only
  rw [← hc]
  simp only [evalMultilinear, sum_mul]
  rw [sum_comm]
  let g (j : ι) : F := if z j then 1 else 0
  have aux (T : Finset ι) : (∏ j ∈ insert i T, g j) = g i * ∏ j ∈ T, g j := by
    by_cases h : i ∈ T
    · rw [insert_eq_of_mem h]
      cases hi : z i with
      | true => simp [g, hi]
      | false =>
        have hz : ∏ j ∈ T, g j = 0 := prod_eq_zero h (by simp [g, hi])
        rw [hz, mul_zero]
    · exact prod_insert h
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  change (∑ T : Finset ι, c T * ∏ i ∈ insert i T, g i) =
    if z i then ∑ T : Finset ι, c T * ∏ j ∈ T, g j else 0
  simp only [aux]
  cases hi : z i <;> simp [g, hi]

/-- Interpolation by exposing one relevant bit at a time. -/
private theorem rep_local (S : Finset ι) (f : (ι → Bool) → F)
    (h : ∀ z y, (∀ i ∈ S, z i = y i) → f z = f y) : Rep S.card f := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    rw [show f = (fun _ => f (fun _ => false)) from funext fun z =>
      h z _ (fun i hi => False.elim (notMem_empty i hi))]
    exact rep_const _ _
  | @insert i S hi ih =>
    let g (b : Bool) (z : ι → Bool) := f (Function.update z i b)
    have hg (b : Bool) : Rep S.card (g b) := by
      apply ih
      intro z y he
      apply h
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp
      · have hji : j ≠ i := by rintro rfl; contradiction
        simp [Function.update_of_ne hji, he j hj]
    rw [card_insert_of_notMem hi]
    have hsplit : f = fun z => g false z + (if z i then g true z - g false z else 0) := by
      funext z
      cases hzi : z i with
      | false => simp [g, ← hzi]
      | true =>
        have hu : Function.update z i true = z := by rw [← hzi, Function.update_eq_self]
        simp [g, hu]
    rw [hsplit]
    exact ((hg false).weaken (Nat.le_succ _)).add (((hg true).sub (hg false)).bit i)

end Local

variable {L : ℕ}

variable (F : Type*) [Field F]

private noncomputable def flow (v w : Vertex L) (z : Coord L → Bool) : F := by
  classical
  exact if edge z v w then 1 else 0

private theorem rep_flow (v w : Vertex L) : Rep 4 (flow F v w) := by
  classical
  let S : Finset (Coord L) :=
    {(v, true, false), (v, true, true), (w, false, false), (w, false, true)}
  have hc : S.card ≤ 4 := by
    unfold S
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    simp
  refine (rep_local S _ ?_).weaken hc
  intro z y h
  have h₁ := h (v, true, false) (by simp [S])
  have h₂ := h (v, true, true) (by simp [S])
  have h₃ := h (w, false, false) (by simp [S])
  have h₄ := h (w, false, true) (by simp [S])
  have hiff : edge z v w ↔ edge y v w := by simp only [edge, h₁, h₂, h₃, h₄]
  simp only [flow, hiff]

private noncomputable def charge (v : Vertex L) (z : Coord L → Bool) : F :=
  (if v = start L then 1 else 0) +
    (∑ u, flow F u v z) - (∑ w, flow F v w z)

private theorem sum_charge (z : Coord L → Bool) : ∑ v, charge F v z = 1 := by
  unfold charge
  rw [sum_sub_distrib, sum_add_distrib, sum_comm (f := fun v u => flow F u v z)]
  simp

private theorem charge_zero (z : Coord L → Bool) (v : Vertex L)
    (h : ¬ relation z v) : charge F v z = 0 := by
  classical
  have hin : ∑ u, flow F u v z = if ∃ u, edge z u v then (1 : F) else 0 := by
    split
    · rename_i hex
      obtain ⟨u, hu⟩ := hex
      rw [sum_eq_single u]
      · simp [flow, hu]
      · exact fun i _ hi => ite_eq_right (fun he => hi (predecessor_unique he hu))
      · simp
    · rename_i hn
      exact sum_eq_zero fun i _ => ite_eq_right (fun he => hn ⟨i, he⟩)
  have hout : ∑ w, flow F v w z = if ∃ w, edge z v w then (1 : F) else 0 := by
    split
    · rename_i hex
      obtain ⟨w, hw⟩ := hex
      rw [sum_eq_single w]
      · simp [flow, hw]
      · exact fun i _ hi => ite_eq_right (fun he => hi (successor_unique he hw))
      · simp
    · rename_i hn
      exact sum_eq_zero fun i _ => ite_eq_right (fun he => hn ⟨i, he⟩)
  rw [charge, hin, hout]
  by_cases hs : v = start L
  · subst v
    have ho : ∃ w, edge z (start L) w := by
      by_contra hno
      exact h (Or.inl ⟨rfl, hno⟩)
    simp [no_predecessor_start, ho]
  · have ht : (∃ u, edge z u v) ↔ ∃ w, edge z v w := by
      by_cases ho : ∃ w, edge z v w <;> by_cases hi : ∃ u, edge z u v <;>
        simp_all [relation]
    simp [hs, ht]

/-- A degree-four partition supported on valid grid answers over every field.
The output convention here reports a sink itself. -/
theorem degree_le_four (L : ℕ) :
    ∃ c : Vertex L → Finset (Coord L) → F, (∀ v S, 4 < S.card → c v S = 0) ∧
      (∀ z v, ¬ relation z v → evalMultilinear (c v) z = 0) ∧
      ∀ z, (∑ v, evalMultilinear (c v) z) = 1 := by
  have h (v : Vertex L) : Rep 4 (charge F v) := by
    exact ((rep_const 4 (if v = start L then 1 else 0)).add
      (rep_sum (fun u => rep_flow F u v))).sub (rep_sum (rep_flow F v))
  unfold Rep at h
  choose c hd hc using h
  refine ⟨c, hd, fun z v hv => (hc v z).trans (charge_zero F z v hv), fun z => ?_⟩
  simp only [hc]
  exact sum_charge F z

/-- Every input, including a malformed table, has a valid answer. -/
theorem total (z : Coord L → Bool) : ∃ v, relation z v := by
  by_contra! h
  have hsum := sum_charge ℚ z
  rw [sum_eq_zero (fun v _ => charge_zero ℚ z v (h v))] at hsum
  exact zero_ne_one hsum

end Cslib.Communication.Lifting.Lines.Grid
