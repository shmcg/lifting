/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Basic

/-!
# Parity obstruction to a simultaneous rectangle realization

Complementing Bob turns disjointness into the subset matrix. Over the
two-element field this matrix squares to the identity. Thus a collection
of rectangles with the correct parity of the witness count on every cell
requires at least 2^n labels.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM
namespace Marginals

open Finset
open scoped Classical

variable {n K : ℕ}

private def entry (a b : Bool) : ZMod 2 :=
  if ¬ (a = true ∧ (!b) = true) then 1 else 0

private def subsetMat (n : ℕ) : Matrix (Word n) (Word n) (ZMod 2) :=
  Matrix.of fun x y => ∏ i, entry (x i) (y i)

private theorem entry_mul (a b : Bool) :
    (∑ c : Bool, entry a c * entry c b) = if a = b then 1 else 0 := by
  rw [Fintype.sum_bool]
  cases a <;> cases b <;> decide

private theorem square (n : ℕ) : subsetMat n * subsetMat n = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [subsetMat, Matrix.of_apply, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
        (fun i a => entry (x i) a * entry a (y i))]
  simp only [entry_mul, Fintype.prod_boole]
  split <;> rename_i h
  · rw [ite_eq_left (funext h)]
  · rw [ite_eq_right (fun he => h (funext_iff.mp he))]

/-- Labels accepted jointly by the two local tests. -/
def labels (A B : Fin K → Word n → Prop) (x y : Word n) : Finset (Fin K) :=
  univ.filter fun i => A i x ∧ B i y

/-- Any realization with singleton disjoint counts and even intersecting
counts has exponentially many rectangles, independently of the error bound. -/
theorem parity_rank (A B : Fin K → Word n → Prop)
    (hy : ∀ x y, disj n x y → (labels A B x y).card = 1)
    (hn : ∀ x y, ¬disj n x y → Even (labels A B x y).card) : 2^n ≤ K := by
  let L : Matrix (Word n) (Fin K) (ZMod 2) := Matrix.of fun x i => if A i x then 1 else 0
  let R : Matrix (Fin K) (Word n) (ZMod 2) :=
    Matrix.of fun i y => if B i (fun j => !y j) then 1 else 0
  have prod : L * R = subsetMat n := by
    ext x y
    let z : Word n := fun i => !y i
    have hw : (L * R) x y = ((labels A B x z).card : ZMod 2) := by
      rw [Matrix.mul_apply, labels, ← sum_boole]
      apply sum_congr rfl
      intro i _
      have hi : R i y = if B i z then 1 else 0 := rfl
      rw [hi]
      by_cases ha : A i x <;> simp [L, ha]
    rw [hw]
    have hsub : subsetMat n x y = if disj n x z then 1 else 0 := by
      simp only [subsetMat, Matrix.of_apply, entry, Fintype.prod_boole]
      split <;> rename_i h
      · rw [ite_eq_left (show disj n x z from h)]
      · rw [ite_eq_right (show ¬disj n x z from h)]
    rw [hsub]
    by_cases h : disj n x z
    · rw [ite_eq_left h, hy _ _ h, Nat.cast_one]
    · rw [ite_eq_right h]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp (hn _ _ h))
  calc
    2 ^ n = Fintype.card (Word n) := by simp [Word]
    _ = (subsetMat n * subsetMat n).rank := by rw [square, Matrix.rank_one]
    _ ≤ (subsetMat n).rank := Matrix.rank_mul_le_left _ _
    _ = (L * R).rank := by rw [prod]
    _ ≤ L.rank := Matrix.rank_mul_le_left _ _
    _ ≤ K := by simpa using Matrix.rank_le_card_width L

end Marginals
end Cslib.Communication.Hierarchy.AM
