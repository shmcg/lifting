/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.Blocks

/-!
# Inner product via the square of a binary code

The external coding input is a systematic binary encoder whose coordinatewise
products lie in an additive code separating the systematic symbols. Only the
displayed properties of the encoder are used. In particular, the hypothesis
mentions no communication model.
-/

@[expose] public section

namespace Cslib.Communication.Hierarchy.AM

open Finset

/-- The additive code `carrier` contains the Schur square of the image of
`encode`. Words with different systematic symbols have relative distance at
least `1/q`. This weaker distance condition allows binary serialization. -/
structure SquareCode (r L q : ℕ) where
  encode : Word r → Word L
  pos : Fin r → Fin L
  systematic : ∀ u i, encode u (pos i) = u i
  carrier : Set (Word L)
  zero_mem : 0 ∈ carrier
  add_mem : ∀ {u v}, u ∈ carrier → v ∈ carrier → u + v ∈ carrier
  mul_mem : ∀ u v, encode u * encode v ∈ carrier
  distance : ∀ {u v}, u ∈ carrier → v ∈ carrier → (∃ i, u (pos i) ≠ v (pos i)) →
    L ≤ q * (univ.filter fun i => u i ≠ v i).card

/-- At every dimension we may use an encoder of rate at least `1/p` and
relative distance for distinct systematic outputs at least `1/q`. -/
def GoodSquares (p q : ℕ) : Prop :=
  ∀ r : ℕ, 0 < r → ∃ L, L ≤ p * r ∧ Nonempty (SquareCode r L q)

namespace SquareCode

variable {r L q m : ℕ} (C : SquareCode r L q)

include C in
theorem length_pos (hr : 0 < r) : 0 < L := Nat.zero_lt_of_lt (C.pos ⟨0, hr⟩).isLt

/-- Split the input into `r` blocks of length `m` and encode one column. -/
def column (x : Word (r*m)) (j : Fin m) : Word L :=
  C.encode fun i => x (finProdFinEquiv (i,j))

def first (r : ℕ) (a : Bool) : Word r :=
  fun i => if i.val = 0 then a else false

/-- Put a party's mask in the first block. Multiplication by the encoding of
a unit vector ensures the mask contribution belongs to the square code. -/
def maskBits (a : Bool) : Word L :=
  C.encode (first r a) * C.encode (first r true)

/-- The encoded word of masked inner products. -/
def answers (x y : Side (r*m)) : Word L :=
  (∑ j : Fin m, C.column x.1 j * C.column y.1 j) + C.maskBits x.2 + C.maskBits y.2

theorem answers_mem (x y : Side (r*m)) : C.answers x y ∈ C.carrier := by
  apply C.add_mem _ (C.mul_mem _ _)
  apply C.add_mem _ (C.mul_mem _ _)
  generalize (univ : Finset (Fin m)) = s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact C.zero_mem
  | @insert i s hi ih => rw [sum_insert hi]; exact C.add_mem (C.mul_mem _ _) ih

/-- Extract the parity of the systematic coordinates. -/
def parity (z : Word L) : Bool := ∑ i, z (C.pos i)

private theorem parity_mask (hr : 0 < r) (a : Bool) : C.parity (C.maskBits a) = a := by
  let i₀ : Fin r := ⟨0, hr⟩
  have h (i : Fin r) : C.maskBits a (C.pos i) = if i₀ = i then a else 0 := by
    simp only [maskBits, Pi.mul_apply, C.systematic, first]
    by_cases hi : i.val = 0
    · have : i₀ = i := Fin.ext hi.symm
      simp only [hi, this, ite_true]
      cases a <;> rfl
    · have : i₀ ≠ i := fun h => hi (congrArg Fin.val h.symm)
      simp only [hi, this, ite_false]
      rfl
  simpa only [parity, h] using (Fintype.sum_ite_eq i₀ (fun _ => a))

private theorem dot (x y : Side (r*m)) (i : Fin L) :
    (∑ j : Fin m, C.column x.1 j * C.column y.1 j) i =
      ∑ j : Fin m, C.column x.1 j i * C.column y.1 j i :=
  Finset.sum_apply i univ (fun j : Fin m => C.column x.1 j * C.column y.1 j)

theorem parity_answers (hr : 0 < r) (x y : Side (r*m)) :
    C.parity (C.answers x y) = value x y := by
  have h := Fintype.sum_equiv (finProdFinEquiv (m := r) (n := m))
    (fun ij => x.1 (finProdFinEquiv ij) * y.1 (finProdFinEquiv ij))
    (fun i => x.1 i * y.1 i) (fun _ => rfl)
  rw [Fintype.sum_prod_type] at h
  have hm (b : Bool) : (∑ i, C.maskBits b (C.pos i)) = b := C.parity_mask hr b
  simp only [parity, answers, Pi.add_apply, sum_add_distrib, C.dot x y, hm, value]
  simp only [column, C.systematic, h]

def left (i : Fin L) (b : Bool) (x : Side (r*m)) : Side m :=
  (fun j => C.column x.1 j i, C.maskBits x.2 i + b)

def right (i : Fin L) (y : Side (r*m)) : Side m :=
  (fun j => C.column y.1 j i, C.maskBits y.2 i)

/-- A symbol mismatch is a single masked inner product of the short length. -/
theorem mismatch (i : Fin L) (b : Bool) (x y : Side (r*m)) :
    masked m (C.left i b x) (C.right i y) ↔ C.answers x y i ≠ b := by
  simp only [masked, value, answers, left, right, Pi.add_apply, C.dot x y]
  generalize (∑ j : Fin m, C.column x.1 j i * C.column y.1 j i) = a
  cases a <;> cases (C.maskBits x.2 i) <;> cases (C.maskBits y.2 i) <;> cases b <;> decide

end SquareCode

end Cslib.Communication.Hierarchy.AM
