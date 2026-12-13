/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.ZeroPull

/-!
# A single family of rectangles for all input pairs

At coordinate j, give the bit pair (1,1) the first m slots, then give
(0,0), (0,1), (1,0) one slot each. A common permutation relabels these
rectangles on the entire matrix. Averaging over j then mixes the two
possible witness counts with coefficients determined by the overlap.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM.Marginals

open Finset
open scoped Classical

variable {n K : ℕ}

/-- The first m labels, truncated at K. -/
def initial (m : ℕ) : Finset (Fin K) := univ.filter fun i => i.val < m

theorem card_initial {m : ℕ} (h : m ≤ K) : (initial (K := K) m).card = m := by
  have he : initial (K := K) m = (univ : Finset (Fin m)).map (Fin.castLEEmb h) := by
    ext i
    constructor
    · intro hi
      exact mem_map.mpr ⟨⟨i.val, (mem_filter.mp hi).2⟩, mem_univ _, Fin.ext rfl⟩
    · intro hi
      obtain ⟨a, _, rfl⟩ := mem_map.mp hi
      exact mem_filter.mpr ⟨mem_univ _, a.isLt⟩
  simp [he]

def leftBit (m : ℕ) (i : Fin K) (b : Bool) : Prop :=
  (i.val < m ∧ b = true) ∨ (i.val = m ∧ b = false) ∨
    (i.val = m + 1 ∧ b = false) ∨ (i.val = m + 2 ∧ b = true)

def rightBit (m : ℕ) (i : Fin K) (b : Bool) : Prop :=
  (i.val < m ∧ b = true) ∨ (i.val = m ∧ b = false) ∨
    (i.val = m + 1 ∧ b = true) ∨ (i.val = m + 2 ∧ b = false)

/-- The unpermuted labels accepting the pair (x,y). -/
def slots (j : Fin n) (m : ℕ) (x y : Word n) : Finset (Fin K) :=
  labels (fun i u => leftBit m i (u j)) (fun i v => rightBit m i (v j)) x y

theorem card_slots (j : Fin n) (m : ℕ) (h : 3 + m ≤ K) (x y : Word n) :
    (slots (K := K) j m x y).card = if x j = true ∧ y j = true then m else 1 := by
  cases hx : x j <;> cases hy : y j
  · have he : slots (K := K) j m x y = {⟨m, by omega⟩} := by
      ext i
      simp [slots, labels, leftBit, rightBit, hx, hy, Fin.ext_iff]
      omega
    simp [he]
  · have he : slots (K := K) j m x y = {⟨m + 1, by omega⟩} := by
      ext i
      simp [slots, labels, leftBit, rightBit, hx, hy, Fin.ext_iff]
      omega
    simp [he]
  · have he : slots (K := K) j m x y = {⟨m + 2, by omega⟩} := by
      ext i
      simp [slots, labels, leftBit, rightBit, hx, hy, Fin.ext_iff]
      omega
    simp [he]
  · have he : slots (K := K) j m x y = initial m := by
      ext i
      simp [slots, labels, leftBit, rightBit, hx, hy, initial]
      omega
    simp [he, card_initial (show m ≤ K by omega)]

/-- A family of K labeled rectangles on n-bit words. -/
abbrev Family (n K : ℕ) := (Fin K → Word n → Prop) × (Fin K → Word n → Prop)

/-- The same coordinate, multiplicity and label permutation serve every cell. -/
def genuine (j : Fin n) (m : ℕ) (σ : Equiv.Perm (Fin K)) : Family n K :=
  (fun i x => leftBit m (σ i) (x j), fun i y => rightBit m (σ i) (y j))

theorem labels_genuine (j : Fin n) (m : ℕ) (σ : Equiv.Perm (Fin K)) (x y : Word n) :
    labels (genuine j m σ).1 (genuine j m σ).2 x y = pull σ (slots j m x y) := by
  ext i
  rw [mem_pull]
  unfold slots genuine labels
  constructor <;> intro h <;> exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩

/-- The number of common ones. -/
def overlap (x y : Word n) : ℕ :=
  (univ.filter fun j => x j = true ∧ y j = true).card

theorem overlap_le (x y : Word n) : overlap x y ≤ n := by
  simpa [overlap] using card_filter_le univ (fun j => x j = true ∧ y j = true)

theorem overlap_zero (x y : Word n) : overlap x y = 0 ↔ disj n x y := by
  simp [overlap, card_eq_zero, filter_eq_empty_iff, disj]

theorem avg_slots (m : ℕ) (h : 3 + m ≤ K) (x y : Word n) (f : ℕ → ℝ) (hn : 1 ≤ n) :
    (∑ j : Fin n, f (slots (K := K) j m x y).card) / (n : ℝ) =
      (1 - (overlap x y : ℝ) / n) * f 1 + ((overlap x y : ℝ) / n) * f m := by
  have he (j : Fin n) : f (slots (K := K) j m x y).card =
      f 1 + if x j = true ∧ y j = true then f m - f 1 else 0 := by
    rw [card_slots j m h]
    split <;> ring
  simp only [he, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin, overlap]
  have hpos : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp
  ring

end Cslib.Communication.Hierarchy.AM.Marginals
