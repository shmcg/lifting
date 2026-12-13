/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.ZeroBasic
import Mathlib.Data.Finset.Max

/-!
# Least-coordinate expansion for zero-tests

At a node with fewer than k^(h+1) active rows, select at most k
coordinates to leave each coordinate on fewer than k^h rows. Each branch
then tests for the least present coordinate. Instead of multiplying the
weight of the selected coordinates at each node, pass the union of selected
coordinates down the path and pay for a single replacement at its end.
-/

@[expose] public section

namespace Cslib.Communication.Hierarchy.AM

open Finset

namespace ZeroTest

variable {α : Type} [DecidableEq α]

/-- Test whether none of A's coordinates are present, only on the given rows. -/
def Test (F : Finset (Finset α)) (A : Finset α) (W : ℕ) : Prop :=
  ∃ P : Finset α → ℝ, Weight P W ∧ ∀ S ∈ F, P S = if Disjoint A S then 1 else 0

theorem Test.mono {F : Finset (Finset α)} {A : Finset α} {W W' : ℕ}
    (h : Test F A W) (h' : W ≤ W') : Test F A W' := by
  obtain ⟨P, hp, he⟩ := h
  exact ⟨P, hp.mono h', he⟩

/-- Greedy selection with the threshold fixed throughout one node. -/
private theorem select (A : Finset α) (b k : ℕ) (R : Finset (Finset α))
    (hR : R.card < k*b) :
    ∃ J ⊆ A, J.card ≤ k ∧ ∀ i ∈ A,
      (R.filter fun S => i ∈ S ∧ Disjoint J S).card < b := by
  induction k generalizing R with
  | zero => simp at hR
  | succ k ih =>
    by_cases h : ∃ i ∈ A, b ≤ (R.filter fun S => i ∈ S).card
    · obtain ⟨i, hi, hb⟩ := h
      have hsmall : (R.filter fun S => i ∉ S).card < k*b := by
        rw [Nat.succ_mul] at hR
        have := card_filter_add_card_filter_not (s := R) (fun S => i ∈ S)
        omega
      obtain ⟨J, hj, hc, hf⟩ := ih _ hsmall
      refine ⟨insert i J, insert_subset hi hj, (card_insert_le _ _).trans
        (Nat.succ_le_succ hc), fun l hl => ?_⟩
      simpa only [disjoint_insert_left, filter_filter, and_assoc, and_left_comm, and_comm]
        using hf l hl
    · refine ⟨∅, empty_subset _, by simp, fun i hi => ?_⟩
      have hi' : (R.filter fun S => i ∈ S).card < b :=
        lt_of_not_ge fun hb => h ⟨i, hi, hb⟩
      simpa using hi'

/-- The order only has to be injective on the coordinates of one node. -/
private noncomputable def prior (A : Finset α) (i : α) :=
  A.filter fun j => A.toList.idxOf j < A.toList.idxOf i

private theorem first_present (A S : Finset α) (h : ¬Disjoint A S) :
    ∃ i ∈ A, i ∈ S ∧ Disjoint (prior A i) S ∧
      ∀ j ∈ A, j ≠ i → j ∈ S → ¬Disjoint (prior A j) S := by
  have hn : (A ∩ S).Nonempty := by
    rw [not_disjoint_iff] at h
    obtain ⟨i, hi, hs⟩ := h
    exact ⟨i, mem_inter.mpr ⟨hi, hs⟩⟩
  obtain ⟨i, hi, hm⟩ := exists_min_image (A ∩ S) (fun j => A.toList.idxOf j) hn
  obtain ⟨ha, hs⟩ := mem_inter.mp hi
  refine ⟨i, ha, hs, disjoint_left.mpr ?_, fun j hj hne hjs hd => ?_⟩
  · intro j hj hjs
    obtain ⟨hja, hji⟩ := mem_filter.mp hj
    exact hji.not_ge (hm j (mem_inter.mpr ⟨hja,hjs⟩))
  · have hlt : A.toList.idxOf i < A.toList.idxOf j := by
      apply lt_of_le_of_ne (hm j (mem_inter.mpr ⟨hj, hjs⟩))
      intro he
      exact hne ((List.idxOf_inj (mem_toList.mpr ha)).mp he).symm
    exact disjoint_left.mp hd (mem_filter.mpr ⟨ha,hlt⟩) hs

private theorem eval_node (A G H S : Finset α) (hh : H ⊆ A)
    (P : α → Finset α → ℝ)
    (hp : ∀ i ∈ A, i ∈ S → P i S = if Disjoint (G ∪ H ∪ prior A i) S then 1 else 0) :
    (if Disjoint (G ∪ H) S then (1 : ℝ) else 0) +
      -(∑ i ∈ A, (if i ∈ S then (1 : ℝ) else 0) * P i S) =
      if Disjoint (G ∪ A) S then 1 else 0 := by
  by_cases hd : Disjoint (G ∪ H) S
  · by_cases ha : Disjoint A S
    · have hz (i) (hi : i ∈ A) : (if i ∈ S then (1 : ℝ) else 0) * P i S = 0 := by
        simp [disjoint_left.mp ha hi]
      rw [sum_eq_zero hz, ite_eq_left hd, ite_eq_left (disjoint_union_left.mpr
        ⟨(disjoint_union_left.mp hd).1, ha⟩)]
      simp
    · obtain ⟨i, hi, his, hprior, hlater⟩ := first_present A S ha
      rw [sum_eq_single_of_mem i hi]
      · rw [hp i hi his, ite_eq_left his, ite_eq_left hd, ite_eq_left (disjoint_union_left.mpr ⟨hd,hprior⟩)]
        simp [ha]
      · intro j hj hne
        by_cases hjs : j ∈ S
        · rw [hp j hj hjs]
          simp [hlater j hj hne hjs]
        · simp [hjs]
  · have hg : ¬Disjoint (G ∪ A) S :=
      fun h => hd (h.mono_left (union_subset_union (Subset.refl _) hh))
    have hz (i) (hi : i ∈ A) : (if i ∈ S then (1 : ℝ) else 0) * P i S = 0 := by
      by_cases his : i ∈ S
      · rw [hp i hi his, ite_eq_right (fun h => hd (disjoint_union_left.mp h).1)]
        exact mul_zero _
      · simp [his]
    rw [sum_eq_zero hz, ite_eq_right hd, ite_eq_right hg]
    simp

/-- The accumulated guard G contributes to the weight only through the
replacement budget W. Descendants restrict the row family R but invoke
the same replacement theorem on the starting family F. -/
private theorem guarded (F : Finset (Finset α)) (v k d W : ℕ)
    (replace : ∀ J : Finset α, J.card ≤ d → Test F J W)
    (h : ℕ) (R : Finset (Finset α)) (A G : Finset α) (hr : R ⊆ F) (ha : A.card ≤ v)
    (hc : (R.filter fun S => Disjoint G S).card < k^h) (hg : G.card + k*h ≤ d) :
    Test R (G ∪ A) ((v+1)^h * W) := by
  induction h generalizing R A G with
  | zero =>
    refine ⟨fun _ => 0, Weight.zero.mono (Nat.zero_le _), fun S hs => ?_⟩
    have he : (R.filter fun S => Disjoint G S) = ∅ :=
      card_eq_zero.mp (by simpa using hc)
    have hd : ¬Disjoint G S := fun hd => by
      have hmem := mem_filter.mpr ⟨hs, hd⟩
      rw [he] at hmem
      exact notMem_empty _ hmem
    simp [hd]
  | succ h ih =>
    rw [pow_succ'] at hc
    rw [Nat.mul_succ] at hg
    obtain ⟨H, hh, hcard, hrest⟩ := select A (k^h) k _ hc
    have hg' : (G ∪ H).card + k*h ≤ d := by
      have := card_union_le G H
      omega
    obtain ⟨B, hw, hB⟩ := replace (G ∪ H) (by omega)
    have child (i : α) (hi : i ∈ A) :
        Test (R.filter fun S => i ∈ S) (G ∪ H ∪ prior A i) ((v+1)^h * W) := by
      refine ih _ _ _ ((filter_subset _ _).trans hr) ((card_filter_le _ _).trans ha) ?_ hg'
      simpa only [filter_filter, disjoint_union_left, and_assoc, and_comm, and_left_comm]
        using hrest i hi
    unfold Test at child
    choose! P hP hval using child
    let Q := fun i S => (if i ∈ S then (1 : ℝ) else 0) * P i S
    have hwQ (i) (hi : i ∈ A) : Weight (Q i) ((v+1)^h * W) := by
      simpa only [one_mul] using (Weight.var i).mul (hP i hi)
    have hw' := hw.add (Weight.sum A hwQ).neg
    refine ⟨_, hw'.mono ?_, fun S hs => ?_⟩
    · rw [pow_succ', Nat.mul_assoc, Nat.succ_mul, Nat.add_comm _ ((v+1)^h * W)]
      exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _)))
        (Nat.mul_le_mul_right _ ha)
    · rw [hB S (hr hs)]
      exact eval_node A G H S hh P fun i hi his => hval i hi S (mem_filter.mpr ⟨hs, his⟩)

/-- A single stage replaces tests on v coordinates by tests on at most k h
coordinates with a multiplicative weight cost at most (v+1)^h. -/
theorem stage {F : Finset (Finset α)} {A : Finset α} {v k h W : ℕ}
    (ha : A.card ≤ v) (hf : F.card < k^h)
    (replace : ∀ J : Finset α, J.card ≤ k*h → Test F J W) :
    Test F A ((v+1)^h * W) := by
  simpa only [empty_union] using guarded F v k (k*h) W replace h F A ∅
    (Subset.refl _) ha (by simpa using hf) (by simp)

/-- Expanding the product of all literals gives a direct test on few coordinates. -/
theorem direct (F : Finset (Finset α)) (A : Finset α) : Test F A (2^A.card) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨_, Weight.one, fun _ _ => by simp⟩
  | @insert i A hi ih =>
    obtain ⟨P, hp, he⟩ := ih
    rw [card_insert_of_notMem hi, pow_succ']
    refine ⟨_, (Weight.one.add (Weight.var i).neg).mul hp, fun S hs => ?_⟩
    rw [he S hs]
    by_cases his : i ∈ S <;> simp [his]

end ZeroTest
end Cslib.Communication.Hierarchy.AM
