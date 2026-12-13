/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.Formula
public import Lifting.Hierarchy.UniformShifts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# From one surviving set to an exact second-level protocol

A greedy choice of translates cuts the uncovered population by half after
at most `d` steps if every point is hit by a fraction at least `1/d` of the
translates. Integer estimates suffice throughout.
-/

namespace Cslib.Communication.Hierarchy

open Finset
open scoped Classical

section Greedy

variable {U G : Type} [Fintype G] [Nonempty G] {hit : G → U → Prop} {d : ℕ}

private theorem greedy_step (h : ∀ u, Fintype.card G ≤ d * (univ.filter fun g => hit g u).card)
    (A : Finset U) : ∃ g, A.card ≤ d * (A.filter (hit g)).card := by
  have hsum : (∑ _ : G, A.card) ≤ ∑ g : G, d * (A.filter (hit g)).card := by
    calc
      _ = ∑ _ ∈ A, Fintype.card G := by simp [Nat.mul_comm]
      _ ≤ ∑ u ∈ A, d * (univ.filter fun g => hit g u).card := sum_le_sum fun u _ => h u
      _ = _ := by simp only [card_filter, ← mul_sum]; rw [sum_comm]
  by_contra! hbad
  exact hsum.not_gt (sum_lt_sum_of_nonempty univ_nonempty fun g _ => hbad g)

private noncomputable def missed (A : Finset U) (hit : G → U → Prop) (T : Finset G) : Finset U :=
  A.filter fun u => ∀ g ∈ T, ¬ hit g u

/-- After `j` choices at most a fraction `d/(d+j)` of the population remains. -/
private theorem greedy_batch (h : ∀ u, Fintype.card G ≤ d * (univ.filter fun g => hit g u).card)
    (A : Finset U) (j : ℕ) : ∃ T : Finset G,
      T.card ≤ j ∧ (d + j) * (missed A hit T).card ≤ d * A.card := by
  induction j with
  | zero => exact ⟨∅, by simp [missed]⟩
  | succ j ih =>
    obtain ⟨T, ht, hT⟩ := ih
    let B := missed A hit T
    obtain ⟨g, hg⟩ := greedy_step h B
    refine ⟨insert g T, (card_insert_le g T).trans (Nat.succ_le_succ ht), ?_⟩
    have hnew : missed A hit (insert g T) = B.filter (fun u => ¬ hit g u) := by
      ext u
      simp [B, missed, and_left_comm, and_comm]
    rw [hnew]
    have hpartition := congrArg (d * ·) (card_filter_add_card_filter_not (s := B) (hit g))
    rw [mul_add] at hpartition
    have hle := card_filter_le B (fun u => ¬ hit g u)
    have hle' := Nat.mul_le_mul_left j hle
    change (d + j) * B.card ≤ _ at hT
    rw [add_mul] at hT
    rw [← add_assoc, add_mul, one_mul, add_mul]
    omega

/-- Integer contraction, restarting the batch after each halving. -/
private theorem greedy_rounds (hd : 0 < d)
    (h : ∀ u, Fintype.card G ≤ d * (univ.filter fun g => hit g u).card)
    (A : Finset U) (r : ℕ) : ∃ T : Finset G,
      T.card ≤ d * r ∧ 2 ^ r * (missed A hit T).card ≤ A.card := by
  induction r with
  | zero => exact ⟨∅, by simp [missed]⟩
  | succ r ih =>
    obtain ⟨T, ht, hT⟩ := ih
    obtain ⟨S, hs, hS⟩ := greedy_batch h (missed A hit T) d
    refine ⟨T ∪ S, ?_, ?_⟩
    · rw [Nat.mul_succ]
      exact (card_union_le _ _).trans (Nat.add_le_add ht hs)
    · have hnew : missed A hit (T ∪ S) = missed (missed A hit T) hit S := by
        ext u
        simp only [missed, mem_filter, mem_union]
        grind
      rw [← mul_two, mul_assoc] at hS
      rw [hnew, pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_left hS hd)).trans hT

private theorem greedy_cover [Fintype U] {q : ℕ} (hq : Fintype.card U ≤ 2 ^ q) (hd : 0 < d)
    (h : ∀ u, Fintype.card G ≤ d * (univ.filter fun g => hit g u).card) :
    ∃ T : Finset G, T.card ≤ d * (q + 1) ∧ ∀ u, ∃ g ∈ T, hit g u := by
  obtain ⟨T, ht, hT⟩ := greedy_rounds hd h univ (q + 1)
  refine ⟨T, ht, fun u => ?_⟩
  by_contra! hu
  have hm : 1 ≤ (missed univ hit T).card :=
    card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩⟩
  rw [card_univ] at hT
  have hlt : 2 ^ q < 2 ^ (q + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact hlt.not_ge ((Nat.le_mul_of_pos_right _ hm).trans (hT.trans hq))

end Greedy

variable {X Y : Type} [Fintype X] [Fintype Y] {f W : X → Y → Prop} {q b : ℕ}

private theorem hit_mass {G : Type} [Fintype G]
    (hsound : ∀ x y, W x y → f x y) (hmass : mass f ≤ 2 ^ b * mass W)
    (x : G → X) (y : G → Y)
    (e : G ≃ {p : X × Y // f p.1 p.2}) (he : ∀ g, (e g).val = (x g, y g)) :
    Fintype.card G ≤ 2 ^ b * (univ.filter fun g => W (x g) (y g)).card := by
  let toF (p : {p : X × Y // W p.1 p.2}) : {p : X × Y // f p.1 p.2} :=
    ⟨p.val, hsound _ _ p.property⟩
  let send (p : {p : X × Y // W p.1 p.2}) : {g // W (x g) (y g)} :=
    ⟨e.symm (toF p), by
      have h := he (e.symm (toF p))
      rw [e.apply_symm_apply] at h
      have hp : W (toF p).val.1 (toF p).val.2 := p.property
      rw [h] at hp
      exact hp⟩
  have hinj : Function.Injective send := by
    intro u v h
    have huv : toF u = toF v := e.symm.injective (congrArg Subtype.val h)
    have hval := congrArg Subtype.val huv
    exact Subtype.ext hval
  rw [Fintype.card_congr e, ← Fintype.card_subtype]
  exact hmass.trans (Nat.mul_le_mul_left _ (Fintype.card_le_of_injective send hinj))

/-- A single sound coNP witness accepting at least a `2⁻ᵇ` fraction of all positives
yields an exact second-level protocol by uniform local shifts. -/
public theorem UniformShifts.of_witness (h : UniformShifts f)
    (hsize : Fintype.card (X × Y) ≤ 2 ^ q) (hW : P 1 b W)
    (hsound : ∀ x y, W x y → f x y) (hmass : mass f ≤ 2 ^ b * mass W) :
    S 2 (b + Nat.clog 2 (q + 1)) f := by
  obtain ⟨G, instG, neG, left, right, hf, htrans⟩ := h
  let hit (g : G) (u : {p : X × Y // f p.1 p.2}) :=
    W (left g u.val.1) (right g u.val.2)
  have hd (u) : Fintype.card G ≤ 2 ^ b * (univ.filter fun g => hit g u).card := by
    obtain ⟨e, he⟩ := htrans _ _ u.property
    exact hit_mass hsound hmass (fun g => left g u.val.1) (fun g => right g u.val.2) e he
  have hq := (Fintype.card_subtype_le (fun p : X × Y => f p.1 p.2)).trans hsize
  obtain ⟨T, ht, hT⟩ := greedy_cover hq (Nat.two_pow_pos b) hd
  have hcard : Fintype.card T ≤ Fintype.card (Fin (2 ^ (b + Nat.clog 2 (q + 1)))) := by
    rw [Fintype.card_coe, Fintype.card_fin, pow_add]
    exact ht.trans (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _))
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le hcard
  let seed := Function.extend i (fun g : T => g.val) (fun _ => Classical.choice neG)
  rw [S]
  refine ⟨fun j x y => ¬ W (left (seed j) x) (right (seed j) y), ?_, ?_⟩
  · intro j
    exact S.mono (S.pull hW (left (seed j)) (right (seed j))) (Nat.le_add_right _ _)
  · intro x y
    simp only [branch, one_ne_zero, ite_false, not_not]
    constructor
    · intro hxy
      obtain ⟨g, hg, hw⟩ := hT ⟨(x, y), hxy⟩
      refine ⟨i ⟨g, hg⟩, ?_⟩
      unfold seed
      rw [i.injective.extend_apply]
      exact hw
    · rintro ⟨j, hj⟩
      exact hf _ _ _ (hsound _ _ hj)

end Cslib.Communication.Hierarchy
