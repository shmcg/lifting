/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Boolean functions of bounded Möbius weight

A derivation of `Weight P n` expresses P as a sum of at most n signed
monomials with coefficients of absolute value at most one. Keeping the
derivation avoids choosing or explicitly collecting a coefficient table.
A monomial is the containment test on the set of coordinates equal to one.
-/

@[expose] public section

namespace Cslib.Communication.Hierarchy.AM

/-- Upper bound on the binary logarithm of the weight of a zero-test on s rows. -/
def testBits (s : ℕ) : ℕ :=
  let D := Nat.clog 2 (s+1)+1
  8 * D * (Nat.clog 2 D + 1)

/-- Certificate of an upper bound on the coefficient weight on the Boolean cube. -/
inductive Weight {α : Type} [DecidableEq α] : (Finset α → ℝ) → ℕ → Prop
  | zero : Weight (fun _ => 0) 0
  | monomial (B : Finset α) : Weight (fun S => if B ⊆ S then 1 else 0) 1
  | neg {P n} : Weight P n → Weight (fun S => -P S) n
  | add {P Q n m} : Weight P n → Weight Q m → Weight (fun S => P S + Q S) (n + m)
  | mono {P n m} : Weight P n → n ≤ m → Weight P m
  | smul {P n} {a : ℝ} : Weight P n → |a| ≤ 1 → Weight (fun S => a * P S) n

namespace Weight

variable {α : Type} [DecidableEq α] {P Q : Finset α → ℝ} {m n : ℕ}

theorem one : Weight (α := α) (fun _ => 1) 1 := by
  simpa using monomial (α := α) ∅

theorem var (i : α) : Weight (fun S => if i ∈ S then 1 else 0) 1 := by
  simpa using monomial {i}

theorem sum {ι : Type} (s : Finset ι) {P : ι → Finset α → ℝ} {n : ℕ}
    (h : ∀ i ∈ s, Weight (P i) n) : Weight (fun S => ∑ i ∈ s, P i S) (s.card * n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (α := α))
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul, add_comm]
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self _ _)).add
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem monomial_mul (B : Finset α) (h : Weight Q m) :
    Weight (fun S => (if B ⊆ S then (1 : ℝ) else 0) * Q S) m := by
  induction h with
  | zero => simpa using (zero (α := α))
  | monomial D =>
    convert monomial (B ∪ D) using 1
    funext S
    simp only [Finset.union_subset_iff]
    by_cases h : B ⊆ S <;> simp [h]
  | neg _ ih => simpa only [mul_neg] using ih.neg
  | add _ _ ih ih' => simpa only [mul_add] using ih.add ih'
  | mono _ h ih => exact ih.mono h
  | smul _ ha ih => simpa only [mul_left_comm] using ih.smul ha

/-- Products of monomials correspond to unions of their index sets. -/
theorem mul (h : Weight P n) (h' : Weight Q m) : Weight (fun S => P S * Q S) (n * m) := by
  induction h with
  | zero => simpa using (zero (α := α))
  | monomial B => simpa only [one_mul] using monomial_mul B h'
  | neg _ ih => simpa only [neg_mul] using ih.neg
  | add _ _ ih ih' => simpa only [add_mul] using ih.add ih'
  | mono _ h ih => exact ih.mono (Nat.mul_le_mul_right _ h)
  | smul _ ha ih => simpa only [mul_assoc] using ih.smul ha

end Weight

end Cslib.Communication.Hierarchy.AM
