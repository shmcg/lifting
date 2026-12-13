/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Code
public import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Binary realization of multiplication in a field with 64 elements

Write a symbol in six binary coordinates. The six coordinates together with
their pairwise sums permit recovery of multiplication from binary coordinatewise
products. We keep an ordered array of 36 bits to simplify indexing.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM

open Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 2]

/-- The prime-field inclusion, with the Boolean ring structure on bits. -/
def bitMap (K : Type) [Field K] [CharP K 2] : Bool →+* K where
  toFun b := if b then 1 else 0
  map_zero' := rfl
  map_one' := rfl
  map_add' := by
    rintro (_|_) (_|_) <;> simp [Bool.add_eq_xor, CharTwo.add_self_eq_zero]
  map_mul' := by
    rintro (_|_) (_|_) <;> simp [Bool.mul_eq_and]

theorem bitMap_injective : Function.Injective (bitMap K) := by
  rintro (_|_) (_|_) <;> simp [bitMap]

/-- A symbol serialization into 36 bits with an additive reconstruction
of products. The distinguished position transmits the two binary scalars. -/
structure BinaryProduct (K : Type) [Field K] [CharP K 2] where
  enc : K → Word 36
  dec : Word 36 →+ K
  coord : Fin 36
  systematic : ∀ b : Bool, enc (bitMap K b) coord = b
  mul : ∀ a b, dec (enc a * enc b) = a * b

namespace BinaryProduct

private theorem coordinates [Fintype K] (card : Fintype.card K = 64) :
    ∃ (B : Fin 6 → K) (c : K → Word 6) (i : Fin 6),
      (∀ a, ∑ j, B j * bitMap K (c a j) = a) ∧
      ∀ b, c (bitMap K b) i = b := by
  let : Algebra (ZMod 2) K := (ZMod.castHom (dvd_refl 2) K).toAlgebra
  have dim : Module.finrank (ZMod 2) K = 6 := by
    apply Nat.pow_right_injective (a := 2) (by decide)
    change 2 ^ Module.finrank (ZMod 2) K = 64
    simpa only [ZMod.card, card] using
      (Module.card_eq_pow_finrank (K := ZMod 2) (V := K)).symm
  let B := Module.finBasisOfFinrankEq (ZMod 2) K dim
  let c : K → Word 6 := fun a i => decide (B.repr a i ≠ 0)
  obtain ⟨i, hi⟩ : ∃ i, B.repr 1 i ≠ 0 := by
    by_contra! he
    exact one_ne_zero (B.ext_elem fun i => by simp [he])
  refine ⟨B, c, i, fun a => ?_, fun b => ?_⟩
  · refine Eq.trans ?_ (B.sum_repr a)
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 from by decide) (B.repr a j) with h|h <;>
      simp [c, h, bitMap]
  · cases b <;> simp [bitMap, c, hi]

private def pack (x : Word 6) (i j : Fin 6) : Bool :=
  if i = j then x i else x i + x j

private def entry (B : Fin 6 → K) (w : Fin 6 → Fin 6 → Bool) (i j : Fin 6) : K :=
  if i = j then B i * B j * bitMap K (w i j)
  else if i < j then B i * B j * bitMap K (w i j + w i i + w j j)
  else 0

private theorem cross (a b c d : Bool) :
    (a + b) * (c + d) + a*c + b*d = a*d + b*c := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem entry_mul (B : Fin 6 → K) (x y : Word 6) (i j : Fin 6) :
    entry B (fun k l => pack x k l * pack y k l) i j =
      (if i ≤ j then (B i * bitMap K (x i)) * (B j * bitMap K (y j)) else 0) +
      (if i < j then (B j * bitMap K (x j)) * (B i * bitMap K (y i)) else 0) := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [entry, pack, h, h.le, h.ne, ite_true, ite_false, cross, map_add, map_mul]
    ring
  · simp [entry, pack]
    ring
  · simp [entry, h.ne', h.not_gt, h.not_ge]

omit [CharP K 2] in
private theorem regroup (f : Fin 6 → Fin 6 → K) :
    (∑ i, ∑ j, ((if i ≤ j then f i j else 0) + (if i < j then f j i else 0))) =
      ∑ i, ∑ j, f i j := by
  simp only [sum_add_distrib]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases le_or_gt i j with h|h
  · simp [h, h.not_gt]
  · simp [h, h.not_ge]

private def ix (i j : Fin 6) : Fin 36 := finProdFinEquiv (m := 6) (n := 6) (i,j)

private def decoder (B : Fin 6 → K) : Word 36 →+ K where
  toFun w := ∑ i, ∑ j, entry B (fun i j => w (ix i j)) i j
  map_zero' := by simp [entry]
  map_add' u v := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold entry
    simp only [Pi.add_apply, map_add]
    split
    · ring
    · split <;> ring

/-- No table of irreducible polynomials or particular model of the field is
needed. Every characteristic-two field of order 64 has this serialization. -/
theorem exists_of_card [Fintype K] (card : Fintype.card K = 64) :
    Nonempty (BinaryProduct K) := by
  obtain ⟨B, c, i, expand, hbit⟩ := coordinates card
  let enc : K → Word 36 := fun a j =>
    let kl := (finProdFinEquiv (m := 6) (n := 6)).symm j
    pack (c a) kl.1 kl.2
  have hix (a : K) (k l : Fin 6) : enc a (ix k l) = pack (c a) k l := by simp [enc, ix]
  refine ⟨⟨enc, decoder B, ix i i, ?_, ?_⟩⟩
  · intro b
    rw [hix]
    simp [pack, hbit]
  · intro a b
    change (∑ k, ∑ l, entry B (fun i j => enc a (ix i j) * enc b (ix i j)) k l) = _
    simp only [hix, entry_mul]
    rw [regroup (fun i j => B i * bitMap K (c a i) * (B j * bitMap K (c b j)))]
    simp only [← mul_sum, ← sum_mul, expand]

end BinaryProduct

end Cslib.Communication.Hierarchy.AM
