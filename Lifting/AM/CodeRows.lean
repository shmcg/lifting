/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Code
public import Lifting.AM.Basic

/-!
# Erasures and rows in the coded Tribes reduction

The row indexed by a candidate answer word and an erasure set looks for
a mismatch outside the erasures. Invalid candidates always have a hit.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM.SquareCode

open Finset
open scoped Classical

variable {r L q m u s t : ℕ} (C : SquareCode r L q)

/-- A row specifies an answer word and the positions where tests are skipped. -/
abbrev Row (L : ℕ) := Word L × Finset (Fin L)

def valid (b : Bool) (w : Row L) : Prop :=
  w.1 ∈ C.carrier ∧ C.parity w.1 = b ∧ 4 * q * w.2.card ≤ L

/-- Every valid row has a non-erased position whose mismatch test accepts. -/
def hit (b : Bool) (test : Fin L → Bool → Prop) : Prop :=
  ∀ w : Row L, C.valid b w → ∃ i, i ∉ w.2 ∧ test i (w.1 i)

/-- A symbol is bad when either of its two tests errs. -/
def bad (z : Word L) (test : Fin L → Bool → Prop) : Finset (Fin L) :=
  univ.filter fun i => ¬ ∀ a, test i a ↔ z i ≠ a

/-- With few bad symbols, precisely the actual parity admits a disjoint row. -/
theorem hit_iff (hr : 0 < r) {z : Word L} (hz : z ∈ C.carrier)
    (b : Bool) (test : Fin L → Bool → Prop)
    (hbad : 4 * q * (bad z test).card ≤ L) :
    ¬ C.hit b test ↔ C.parity z = b := by
  have good (i : Fin L) (hi : i ∉ bad z test) (a : Bool) : test i a ↔ z i ≠ a := by
    simp only [bad, mem_filter, mem_univ, true_and, not_not] at hi
    exact hi a
  constructor
  · intro h
    unfold hit at h
    push Not at h
    obtain ⟨w, ⟨hw, hpar, hsize⟩, htest⟩ := h
    suffices ∀ i, z (C.pos i) = w.1 (C.pos i) by
      rw [← hpar]
      exact sum_congr rfl fun i _ => this i
    by_contra! hne
    have inc : (univ.filter fun i => z i ≠ w.1 i) ⊆ bad z test ∪ w.2 := by
      intro i hi
      by_contra hni
      have h1 : i ∉ bad z test := fun h1 => hni (mem_union_left _ h1)
      have h2 : i ∉ w.2 := fun h2 => hni (mem_union_right _ h2)
      exact htest i h2 ((good i h1 _).mpr (mem_filter.mp hi).2)
    have hdist := (C.distance hz hw hne).trans
      (Nat.mul_le_mul_left q ((card_le_card inc).trans (card_union_le _ _)))
    rw [Nat.mul_add] at hdist
    rw [Nat.mul_assoc] at hsize hbad
    have hL := C.length_pos hr
    omega
  · intro hz' hall
    obtain ⟨i, hi, hi'⟩ := hall (z, bad z test) ⟨hz, hz', hbad⟩
    exact ((good i hi (z i)).mp hi') rfl

private theorem surjective_fin {ι : Type} [Fintype ι] [Nonempty ι] {n : ℕ}
    (hle : Fintype.card ι ≤ n) : ∃ e : Fin n → ι, Function.Surjective e := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin n) by simpa)
  exact ⟨_, Function.invFun_surjective e.injective⟩

/-- For fixed local tests, taking all rows is a single Tribes instance. -/
theorem rows (hr : 0 < r) (hs : L + L ≤ s - 4) (ht : L * 2 ^ u ≤ 2 ^ t)
    (b : Bool) {g : Side m → Side m → Prop} (hg : S 1 u g) :
    ∃ a d : Side (r*m) → Fin (2^(s-4)) → Word (2^t),
      ∀ x y, tribesRect (2^(s-4)) (2^t) (a x) (d y) ↔
        C.hit b (fun i c => g (C.left i c x) (C.right i y)) := by
  let : NeZero L := ⟨(C.length_pos hr).ne'⟩
  obtain ⟨row, hrw⟩ := surjective_fin (ι := Row L) (n := 2^(s-4)) (by
    simpa [Row, Word, Fintype.card_fun, Fintype.card_finset, pow_add] using
      Nat.pow_le_pow_right (by decide : 0 < 2) hs)
  obtain ⟨col, hcol⟩ := surjective_fin (ι := Fin L × Fin (2^u)) (n := 2^t) (by simpa)
  rw [S] at hg
  obtain ⟨rect, hrect, hiff⟩ := hg
  simp only [S] at hrect
  choose l d hld using hrect
  refine ⟨fun x j k => decide (C.valid b (row j) →
            (col k).1 ∉ (row j).2 ∧
              l (col k).2 (C.left (col k).1 ((row j).1 (col k).1) x)),
          fun y j k => decide (C.valid b (row j) →
            d (col k).2 (C.right (col k).1 y)), ?_⟩
  intro x y
  simp only [tribesRect, decide_eq_true_eq, hit]
  constructor
  · intro h w hw
    obtain ⟨j, rfl⟩ := hrw w
    obtain ⟨k, hk, hk'⟩ := h j
    refine ⟨(col k).1, (hk hw).1, (hiff _ _).mpr ⟨(col k).2, ?_⟩⟩
    exact (hld _ _ _).mpr ⟨(hk hw).2, hk' hw⟩
  · intro h j
    by_cases hw : C.valid b (row j)
    · obtain ⟨i, hi, htest⟩ := h (row j) hw
      obtain ⟨k, hk⟩ := (hiff _ _).mp htest
      obtain ⟨l', hl'⟩ := hcol (i, k)
      refine ⟨l', ?_⟩
      rw [hl']
      have h' := (hld _ _ _).mp (show rect k _ _ from hk)
      exact ⟨fun _ => ⟨hi, h'.1⟩, fun _ => h'.2⟩
    · exact ⟨⟨0, Nat.two_pow_pos _⟩, fun h => (hw h).elim, fun h => (hw h).elim⟩

end Cslib.Communication.Hierarchy.AM.SquareCode
