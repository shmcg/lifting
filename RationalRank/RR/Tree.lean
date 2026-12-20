/-
The section BinarySearch below adapts the corresponding private lemmas from
CslibFrontier.Computability.DecisionTree.AndSparsity to arbitrary finite index types.
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under the Apache 2.0 license.
-/

import CslibFrontier.Computability.DecisionTree.And
import CslibFrontier.Foundations.Data.BitString.Support.Equiv
import CslibFrontier.Foundations.Data.Nat.Clog
import Mathlib.Data.Fintype.Powerset

/-!
# Compiling a two-counter strategy into an AND decision tree

Follow the successive positive answers until the function is constant.
Query the union of all these blocks. On a negative answer, binary-search for
the first failed block and continue with the corresponding negative subtree.
-/

namespace RR

open Cslib Cslib.BitString Cslib.AndDecisionTree Finset

section BinarySearch

variable {ι : Type} [DecidableEq ι]

/-- Union of a list of blocks. -/
private def listUnion : List (Finset ι) → Finset ι :=
  List.foldr (· ∪ ·) ∅

private theorem listUnion_nil : listUnion ([] : List (Finset ι)) = ∅ := rfl

private theorem listUnion_cons (B : Finset ι) (Bs : List (Finset ι)) :
    listUnion (B :: Bs) = B ∪ listUnion Bs := rfl

private theorem listUnion_append (L R : List (Finset ι)) :
    listUnion (L ++ R) = listUnion L ∪ listUnion R := by
  induction L with
  | nil => simp [listUnion]
  | cons B L ih => rw [listUnion_cons, List.cons_append, listUnion_cons, ih, Finset.union_assoc]

private theorem andOn_eq_true_iff_subset_supportEquiv [Fintype ι] (S : Finset ι) (x : ι → Bool) :
    andOn S x = true ↔ S ⊆ supportEquiv x := by
  rw [andOn_eq_true_iff, Finset.subset_iff]
  refine forall₂_congr fun i _ => ?_
  rw [mem_supportEquiv]

/-- Binary-search AND-decision tree locating the first block in `Bs` not contained in `x`, given
that `acc ⊆ supp(x)` and `¬ (acc ∪ listUnion Bs) ⊆ supp(x)` (McGuire, Section 4). -/
private def binarySearchPrefix (acc : Finset ι) (Bs : List (Finset ι))
    (onFail : Finset ι → Finset ι → AndDecisionTree ι Bool) :
    AndDecisionTree ι Bool :=
  match h : Bs with
  | [] => .leaf false
  | [B] => onFail acc B
  | _ :: _ :: _ =>
    let mid := Bs.length / 2
    let L := Bs.take mid
    let R := Bs.drop mid
    .node (acc ∪ listUnion L)
      (binarySearchPrefix acc L onFail)
      (binarySearchPrefix (acc ∪ listUnion L) R onFail)
termination_by Bs.length
decreasing_by
  all_goals
    simp [h]
    omega

private theorem depth_binarySearchPrefix_le (D : ℕ)
    (onFail : Finset ι → Finset ι → AndDecisionTree ι Bool)
    (Bs : List (Finset ι)) (acc : Finset ι) (hne : Bs ≠ [])
    (hD : ∀ (j : ℕ) (hj : j < Bs.length),
      (onFail (acc ∪ listUnion (Bs.take j)) Bs[j]).depth ≤ D) :
    (binarySearchPrefix acc Bs onFail).depth ≤ Nat.clog 2 Bs.length + D := by
  match h : Bs with
  | [] => exact (hne rfl).elim
  | [B] =>
    unfold binarySearchPrefix
    simpa [listUnion_nil] using hD 0 (by simp)
  | B :: B₂ :: rest =>
    set Bs' : List (Finset ι) := B :: B₂ :: rest
    have hN2 : 2 ≤ Bs'.length := by simp [Bs']
    set mid := Bs'.length / 2
    set L := Bs'.take mid
    set R := Bs'.drop mid
    have hLlen : L.length = mid := by
      simp [L, mid]
      omega
    have hRlen : R.length = Bs'.length - mid := by simp [R]
    have hleft := depth_binarySearchPrefix_le D onFail L acc
      (List.ne_nil_of_length_pos (by omega)) fun j hj => by
        have htake : L.take j = Bs'.take j := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        simpa only [htake, L, List.getElem_take] using hD j (by omega)
    have hright := depth_binarySearchPrefix_le D onFail R (acc ∪ listUnion L)
      (List.ne_nil_of_length_pos (by omega)) fun j hj => by
        have hunion : acc ∪ listUnion L ∪ listUnion (R.take j) =
            acc ∪ listUnion (Bs'.take (mid + j)) := by
          rw [Finset.union_assoc, ← listUnion_append, ← List.take_add]
        simpa only [hunion, R, List.getElem_drop] using hD (mid + j) (by omega)
    have hnode : binarySearchPrefix acc Bs' onFail =
        .node (acc ∪ listUnion L) (binarySearchPrefix acc L onFail)
          (binarySearchPrefix (acc ∪ listUnion L) R onFail) := by
      rw [binarySearchPrefix]
    rw [hnode, depth_node]
    have hcL : Nat.clog 2 L.length + 1 ≤ Nat.clog 2 Bs'.length :=
      Nat.clog_add_one_le_of_le_div Nat.one_lt_two (by omega) (by omega)
    have hcR : Nat.clog 2 R.length + 1 ≤ Nat.clog 2 Bs'.length :=
      Nat.clog_add_one_le_of_le_div Nat.one_lt_two (by omega) (by omega)
    omega
termination_by Bs.length
decreasing_by
  all_goals
    simp
    omega

private theorem eval_binarySearchPrefix [Fintype ι] (val : Bool) (x : ι → Bool)
    (onFail : Finset ι → Finset ι → AndDecisionTree ι Bool)
    (Bs : List (Finset ι)) (acc : Finset ι) (hne : Bs ≠ [])
    (hacc : acc ⊆ supportEquiv x) (hnot : ¬ acc ∪ listUnion Bs ⊆ supportEquiv x)
    (heval : ∀ (j : ℕ) (hj : j < Bs.length),
      acc ∪ listUnion (Bs.take j) ⊆ supportEquiv x →
      ¬ Bs[j] ⊆ supportEquiv x →
      (onFail (acc ∪ listUnion (Bs.take j)) Bs[j]).eval x = val) :
    (binarySearchPrefix acc Bs onFail).eval x = val := by
  match h : Bs with
  | [] => exact (hne rfl).elim
  | [B] =>
    unfold binarySearchPrefix
    have hnotB : ¬ B ⊆ supportEquiv x := fun hB =>
      hnot (by simpa [listUnion] using Finset.union_subset hacc hB)
    simpa [listUnion_nil] using heval 0 (by simp) (by simpa [listUnion_nil] using hacc) hnotB
  | B :: B₂ :: rest =>
    set Bs' : List (Finset ι) := B :: B₂ :: rest
    have hN2 : 2 ≤ Bs'.length := by simp [Bs']
    set mid := Bs'.length / 2
    set L := Bs'.take mid
    set R := Bs'.drop mid
    have hLlen : L.length = mid := by
      simp [L, mid]
      omega
    have hRlen : R.length = Bs'.length - mid := by simp [R]
    have hnode : binarySearchPrefix acc Bs' onFail =
        .node (acc ∪ listUnion L) (binarySearchPrefix acc L onFail)
          (binarySearchPrefix (acc ∪ listUnion L) R onFail) := by
      rw [binarySearchPrefix]
    rw [hnode, eval_node]
    cases hq : andOn (acc ∪ listUnion L) x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnotL : ¬ acc ∪ listUnion L ⊆ supportEquiv x := by
        rw [← andOn_eq_true_iff_subset_supportEquiv, hq]
        decide
      refine eval_binarySearchPrefix val x onFail L acc
        (List.ne_nil_of_length_pos (by omega)) hacc hnotL fun j hj hpre hfail => ?_
      have htake : L.take j = Bs'.take j := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [htake] at hpre ⊢
      rw [List.getElem_take] at hfail ⊢
      exact heval j (by omega) hpre hfail
    · simp only [↓reduceIte]
      have haccL : acc ∪ listUnion L ⊆ supportEquiv x :=
        (andOn_eq_true_iff_subset_supportEquiv _ _).mp hq
      have hnotR : ¬ acc ∪ listUnion L ∪ listUnion R ⊆ supportEquiv x := by
        rw [Finset.union_assoc, ← listUnion_append, List.take_append_drop]
        exact hnot
      refine eval_binarySearchPrefix val x onFail R (acc ∪ listUnion L)
        (List.ne_nil_of_length_pos (by omega)) haccL hnotR fun j hj hpre hfail => ?_
      have hunion : acc ∪ listUnion L ∪ listUnion (R.take j) =
          acc ∪ listUnion (Bs'.take (mid + j)) := by
        rw [Finset.union_assoc, ← listUnion_append, ← List.take_add]
      rw [hunion] at hpre ⊢
      rw [List.getElem_drop] at hfail ⊢
      exact heval (mid + j) (by omega) hpre hfail
termination_by Bs.length
decreasing_by
  all_goals
    simp
    omega

end BinarySearch

section Strategy

variable {ι : Type} [Fintype ι] [DecidableEq ι] (f : Finset ι → Bool)

/-- A depth-bounded tree whose correctness is required only on the current domain. -/
private def Solves (Ω : Finset (Finset ι)) (D : ℕ) : Prop :=
  ∃ t : AndDecisionTree ι Bool, t.depth ≤ D ∧
    ∀ x : ι → Bool, supportEquiv x ∈ Ω → t.eval x = f (supportEquiv x)

/-- The continuation after passing the prefix with union `acc` and failing block `Q`. -/
private def HandlesFailure (Ω : Finset (Finset ι)) (D : ℕ) (acc Q : Finset ι)
    (t : AndDecisionTree ι Bool) : Prop :=
  t.depth ≤ D ∧ ∀ x : ι → Bool, supportEquiv x ∈ Ω →
    acc ⊆ supportEquiv x → ¬ Q ⊆ supportEquiv x → t.eval x = f (supportEquiv x)

variable (P : ℕ → ℕ → Finset (Finset ι) → Prop) (B : ℕ)
    (hstep : ∀ a b Ω, P a b Ω → (∃ c, ∀ x ∈ Ω, f x = c) ∨
      ∃ Q : Finset ι, 0 < a ∧ 0 < b ∧ P (a-1) B (Ω.filter (fun x => ¬ Q ⊆ x)) ∧
       P a (b-1) (Ω.filter (fun x => Q ⊆ x)))

include hstep in
/-- Unroll the all-yes path, saving a bounded continuation for each possible first failure. -/
private theorem yesPath (a D : ℕ) (ih : ∀ Ω, P a B Ω → Solves f Ω D)
    (b : ℕ) (Ω : Finset (Finset ι)) (h : P (a+1) b Ω) :
    ∃ L : List (Finset ι), L.length ≤ b ∧
      (∃ c, ∀ x ∈ Ω, listUnion L ⊆ x → f x = c) ∧
      ∀ j : ℕ, ∀ hj : j < L.length, ∃ t,
        HandlesFailure f Ω D (listUnion (L.take j)) L[j] t := by
  induction b using Nat.strong_induction_on generalizing Ω with
  | ind b recPath =>
    rcases hstep _ _ _ h with ⟨c, hc⟩ | ⟨Q, _, hb, hno, hyes⟩
    · refine ⟨[], Nat.zero_le _, ⟨c, fun x hx _ => hc x hx⟩, ?_⟩
      intro j hj
      exact (Nat.not_lt_zero j hj).elim
    obtain ⟨L, hlen, ⟨c, hc⟩, hfail⟩ := recPath (b-1) (by omega) _ hyes
    refine ⟨Q :: L, by rw [List.length_cons]; omega, ⟨c, ?_⟩, ?_⟩
    · intro x hx hsub
      rw [listUnion_cons, Finset.union_subset_iff] at hsub
      exact hc x (Finset.mem_filter.mpr ⟨hx, hsub.1⟩) hsub.2
    · intro j hj
      cases j with
      | zero =>
        obtain ⟨t, ht, he⟩ := ih _ hno
        refine ⟨t, ht, fun x hx _ hQ => ?_⟩
        exact he x (Finset.mem_filter.mpr ⟨hx, hQ⟩)
      | succ j =>
        obtain ⟨t, ht, he⟩ := hfail j (Nat.lt_of_succ_lt_succ hj)
        refine ⟨t, ht, fun x hx hpre hQ => ?_⟩
        rw [List.take_succ_cons, listUnion_cons, Finset.union_subset_iff] at hpre
        exact he x (Finset.mem_filter.mpr ⟨hx, hpre.1⟩) hpre.2 hQ

/-- Query the whole path and locate the first failure if necessary. -/
private theorem solvePath (Ω : Finset (Finset ι)) (D : ℕ)
    (L : List (Finset ι)) (hlen : L.length ≤ B)
    (hc : ∃ c, ∀ x ∈ Ω, listUnion L ⊆ x → f x = c)
    (hfail : ∀ j : ℕ, ∀ hj : j < L.length, ∃ t,
      HandlesFailure f Ω D (listUnion (L.take j)) L[j] t) :
    Solves f Ω (D + (Nat.clog 2 B + 1)) := by
  classical
  obtain ⟨c, hc⟩ := hc
  by_cases hnil : L = []
  · subst L
    exact ⟨.leaf c, Nat.zero_le _, fun x hx => (hc _ hx (Finset.empty_subset _)).symm⟩
  let onFail (acc Q : Finset ι) : AndDecisionTree ι Bool :=
    if h : ∃ t, HandlesFailure f Ω D acc Q t then h.choose else .leaf false
  have hchoose (j : ℕ) (hj : j < L.length) :
      HandlesFailure f Ω D (listUnion (L.take j)) L[j]
        (onFail (listUnion (L.take j)) L[j]) := by
    unfold onFail
    rw [dite_eq_left (hfail j hj)]
    exact (hfail j hj).choose_spec
  refine ⟨.node (listUnion L) (binarySearchPrefix ∅ L onFail) (.leaf c), ?_, ?_⟩
  · have hd := depth_binarySearchPrefix_le D onFail L ∅ hnil fun j hj => by
      simpa only [Finset.empty_union] using (hchoose j hj).1
    have hlog := Nat.clog_mono_right 2 hlen
    rw [depth_node, depth_leaf]
    omega
  · intro x hx
    simp only [eval_node, andOn_eq_true_iff_subset_supportEquiv]
    split
    · next hsub => exact (hc _ hx hsub).symm
    · next hsub =>
      refine eval_binarySearchPrefix _ x onFail L ∅ hnil (Finset.empty_subset _)
        (by simpa only [Finset.empty_union] using hsub) ?_
      intro j hj hpre hQ
      rw [Finset.empty_union] at hpre ⊢
      exact (hchoose j hj).2 x hx hpre hQ

include hstep in
private theorem solveStrategy (a : ℕ) (Ω : Finset (Finset ι)) (h : P a B Ω) :
    Solves f Ω (a * (Nat.clog 2 B + 1)) := by
  induction a generalizing Ω with
  | zero =>
    rcases hstep _ _ _ h with ⟨c, hc⟩ | ⟨_, ha, _⟩
    · exact ⟨.leaf c, Nat.zero_le _, fun x hx => (hc _ hx).symm⟩
    · exact (Nat.lt_irrefl _ ha).elim
  | succ a ih =>
    obtain ⟨L, hlen, hc, hfail⟩ := yesPath f P B hstep a _ ih B Ω h
    rw [Nat.succ_mul]
    exact solvePath f B Ω _ L hlen hc hfail

end Strategy

/-- A two-counter AND strategy. A no decrements the first counter and resets the second,
while a yes decrements the second counter. Each consecutive run of yes answers can be
processed using one conjunction and at most `⌈log₂ B⌉` further queries. -/
theorem compile {ι : Type} [Fintype ι] [DecidableEq ι] (f : Finset ι → Bool)
    (P : ℕ → ℕ → Finset (Finset ι) → Prop) (A B : ℕ)
    (hstep : ∀ a b Ω, P a b Ω → (∃ c, ∀ x ∈ Ω, f x = c) ∨
      ∃ Q : Finset ι, 0 < a ∧ 0 < b ∧ P (a-1) B (Ω.filter (fun x => ¬ Q ⊆ x)) ∧
       P a (b-1) (Ω.filter (fun x => Q ⊆ x)))
    (hinit : P A B Finset.univ) :
    Cslib.AndDecisionTree.complexity (fun x : ι → Bool => f (Cslib.BitString.supportEquiv x)) ≤
       (A+1)*(Nat.clog 2 (B+1)+1) := by
  obtain ⟨t, hd, he⟩ := solveStrategy f P B hstep A _ hinit
  refine (complexity_le_of_computes (t := t) (fun x => he x (mem_univ _))).trans (hd.trans ?_)
  exact Nat.mul_le_mul (Nat.le_succ _) (Nat.succ_le_succ (Nat.clog_mono_right _ (Nat.le_succ _)))

end RR
