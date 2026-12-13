/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.SpectralBasic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A ternary product distribution for disjointness

Each player selects a single element of each of m triples. In each triple
the two elements agree with probability p. The distribution conditioned on
disjointness is independent of p, which lets us treat functions that are
unbounded on the disjoint inputs.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM.Spectral

open Finset

abbrev Cube (m : ℕ) := Fin m → Fin 3

variable {m : ℕ}

def apart (x y : Cube m) : Prop := ∀ i, x i ≠ y i

def kernel (p : ℝ) (i j : Fin 3) : ℝ := if i = j then p/3 else (1-p)/6

def joint (p : ℝ) (x y : Cube m) : ℝ := ∏ i, kernel p (x i) (y i)

def avg (p : ℝ) : (Cube m → Cube m → ℝ) →ₗ[ℝ] ℝ where
  toFun H := ∑ x, ∑ y, joint p x y * H x y
  map_add' F G := by simp [mul_add, sum_add_distrib]
  map_smul' c F := by simp [mul_left_comm, mul_sum]

theorem avg_eq (p : ℝ) (H : Cube m → Cube m → ℝ) :
    avg p H = ∑ x, ∑ y, joint p x y * H x y := rfl

theorem joint_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x y : Cube m) :
    0 ≤ joint p x y := by
  exact prod_nonneg fun i _ => by
    unfold kernel
    split
    · positivity
    · exact div_nonneg (by linarith) (by norm_num)

theorem joint_total (m : ℕ) (p : ℝ) :
    ∑ x : Cube m, ∑ y : Cube m, joint p x y = 1 := by
  have single (i : Fin 3) : ∑ j, kernel p i j = 1/3 := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> norm_num [kernel] <;> ring
  have h (x : Cube m) : ∑ y : Cube m, joint p x y = (1/3)^m := by
    have h := Fintype.prod_sum (κ := fun _ : Fin m => Fin 3) (fun i j => kernel p (x i) j)
    simp only [joint, ← h, single, prod_const, card_univ, Fintype.card_fin]
  simp only [h, sum_const, card_univ, nsmul_eq_mul, Cube, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  norm_num

theorem joint_zero {x y : Cube m} (h : ¬ apart x y) : joint 0 x y = 0 := by
  unfold apart at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact prod_eq_zero (mem_univ i) (by simp [kernel, hi])

theorem joint_apart {x y : Cube m} (h : apart x y) (p : ℝ) :
    joint p x y = (1-p)^m * joint 0 x y := by
  simp only [joint, kernel, ite_eq_right (h _), prod_const, card_univ, Fintype.card_fin, sub_zero]
  rw [← mul_pow]
  congr 1
  ring

theorem avg_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {H : Cube m → Cube m → ℝ} (hn : ∀ x y, 0 ≤ H x y) : 0 ≤ avg p H := by
  rw [avg_eq]
  exact sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (joint_nonneg h0 h1 x y) (hn x y)

theorem avg_lower {H : Cube m → Cube m → ℝ}
    (hy : ∀ x y, apart x y → 5/12 ≤ H x y) : 5/12 ≤ avg 0 H := by
  have h (x y : Cube m) : joint 0 x y * (5/12) ≤ joint 0 x y * H x y := by
    by_cases h : apart x y
    · exact mul_le_mul_of_nonneg_left (hy x y h) (joint_nonneg le_rfl zero_le_one x y)
    · simp [joint_zero h]
  rw [avg_eq]
  calc
    _ = (∑ x : Cube m, ∑ y : Cube m, joint 0 x y) * (5/12) := by rw [joint_total, one_mul]
    _ ≤ _ := by
      simp only [sum_mul]
      exact sum_le_sum fun x _ => sum_le_sum fun y _ => h x y

theorem avg_upper {H : Cube m → Cube m → ℝ}
    (hf : ∀ x y, ¬ apart x y → H x y ≤ 1/3) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    avg p H ≤ (1-p)^m * avg 0 H + 1/3 := by
  have h (x y : Cube m) : joint p x y * H x y ≤
      (1-p)^m * (joint 0 x y * H x y) + joint p x y * (1/3) := by
    have hn := joint_nonneg h0 h1 x y
    by_cases h : apart x y
    · rw [← mul_assoc, ← joint_apart h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [joint_zero h, zero_mul, mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_left (hf x y h) hn
  rw [avg_eq, avg_eq]
  calc
    _ ≤ ∑ x, ∑ y, ((1-p)^m * (joint 0 x y * H x y) + joint p x y * (1/3)) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => h x y
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul, joint_total, one_mul]

end Cslib.Communication.Hierarchy.AM.Spectral
