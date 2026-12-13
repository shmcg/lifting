/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import Lifting.SoS.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A weighted Gram matrix for a single bit

Write the two positive square roots as `a + b` and `a - b`. Stacking `a` and
`w • b` gives a positive Gram matrix which recovers the original matrices
on evaluation. A cyclic trace inequality controls its squared Frobenius norm.
-/

public section

namespace Cslib.Communication.SoS

open Matrix Finset
open scoped MatrixOrder

variable {R : Type} [Fintype R] [DecidableEq R]

private theorem trace_product_nonneg {M N : Matrix R R ℝ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) : 0 ≤ trace (M * N) := by
  let X := CFC.sqrt M
  have hX : X.PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have hsq : X * X = M := by rw [← sq]; exact CFC.sq_sqrt M hM.nonneg
  have h := (hN.mul_mul_conjTranspose_same X).trace_nonneg
  rwa [hX.isHermitian.eq, trace_mul_cycle, hsq] at h

-- The cross terms cancel under trace even when a and b do not commute.
private theorem trace_cross (a b : Matrix R R ℝ)
    (hp : (a + b).PosSemidef) (hm : (a - b).PosSemidef)
    (hb : b.IsHermitian) :
    trace (b * b * (b * b)) ≤ trace (a * b * (a * b)) := by
  have h := hp.mul_mul_conjTranspose_same b
  rw [hb.eq] at h
  have he := trace_product_nonneg hm h
  have hcross : trace (a * b * (b * b)) = trace (b * b * (a * b)) := trace_mul_comm _ _
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, trace_sub, trace_add,
    Matrix.mul_assoc] at he hcross ⊢
  linarith

private theorem trace_square_bound (a b : Matrix R R ℝ)
    (ha : a.IsHermitian) (hb : b.IsHermitian)
    (hp : (a + b).PosSemidef) (hm : (a - b).PosSemidef) (w : ℝ) (hw : 1 ≤ w) :
    trace ((a * a + w^2 • (b * b)) * (a * a + w^2 • (b * b))) ≤
      trace ((a * a + b * b) * (a * a + b * b)) +
        ((w^4 - 1)/2) * trace ((a * b + b * a) * (a * b + b * a)) := by
  have ha2 : (a * a).PosSemidef := by
    simpa only [ha.eq] using posSemidef_conjTranspose_mul_self a
  have hb2 : (b * b).PosSemidef := by
    simpa only [hb.eq] using posSemidef_conjTranspose_mul_self b
  have hX := trace_product_nonneg ha2 hb2
  have hY := trace_cross a b hp hm hb
  have h₁ : trace (b * b * (a * a)) = trace (a * a * (b * b)) := trace_mul_comm _ _
  have h₂ : trace (a * b * (b * a)) = trace (a * a * (b * b)) := by
    rw [← Matrix.mul_assoc, trace_mul_cycle, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have h₃ : trace (b * a * (a * b)) = trace (a * b * (b * a)) := trace_mul_comm _ _
  have h₄ : trace (b * a * (b * a)) = trace (a * b * (a * b)) := by
    rw [← Matrix.mul_assoc, trace_mul_cycle, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have hw4 : 0 ≤ w^4 - 1 := sub_nonneg.mpr (one_le_pow₀ hw)
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul, smul_eq_mul, trace_add, h₁, h₂, h₃, h₄]
  linarith only [mul_nonneg (sq_nonneg (w^2 - 1)) hX, mul_le_mul_of_nonneg_left hY hw4]

omit [DecidableEq R] in
private theorem frob_sq_as_trace {M : Matrix R R ℝ} (hM : M.IsHermitian) :
    (∑ i, ∑ j, M i j ^ 2) = trace (M * M) := by
  conv_rhs => arg 1; rhs; rw [← hM.eq]
  simp [Matrix.trace, Matrix.mul_apply, sq]

private def stack (a b : Matrix R R ℝ) (w : ℝ) : Matrix (Bool × R) R ℝ :=
  Matrix.of fun x j => if x.1 then w * b x.2 j else a x.2 j

omit [DecidableEq R] in
private theorem stack_sq (a b : Matrix R R ℝ) (w : ℝ)
    (ha : a.IsHermitian) (hb : b.IsHermitian) :
    (stack a b w)ᴴ * stack a b w = a * a + w^2 • (b * b) := by
  ext i j
  have ea (k : R) : a k i = a i k := by simpa using ha.apply i k
  have eb (k : R) : b k i = b i k := by simpa using hb.apply i k
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, Fintype.sum_bool, Matrix.conjTranspose_apply, star_trivial,
    stack, Matrix.of_apply, Bool.false_eq_true, ite_true, ite_false, ea, eb, Finset.mul_sum]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun k _ => by ring

omit [DecidableEq R] in
private theorem eval_stack (a b : Matrix R R ℝ) (w : ℝ) (hw : 1 ≤ w)
    (ha : a.IsHermitian) (hb : b.IsHermitian) (e : Bool) (i j : R) :
    (∑ s : Bool, ∑ t : Bool, coeff w s e * coeff w t e *
        (stack a b w * (stack a b w)ᴴ) (s,i) (t,j)) =
      (a * a + b * b) i j + (if e then -1 else 1) * (a * b + b * a) i j := by
  have ea (k : R) : a j k = a k j := by simpa using ha.apply k j
  have eb (k : R) : b j k = b k j := by simpa using hb.apply k j
  have hw0 : w ≠ 0 := by linarith
  cases e <;>
    simp only [coeff, Fintype.sum_bool, Matrix.mul_apply, Matrix.add_apply,
      Matrix.conjTranspose_apply, star_trivial, stack, Matrix.of_apply, Bool.false_eq_true,
      ite_true, ite_false, ea, eb, Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    exact sum_congr rfl fun k _ => by field_simp; ring

omit [DecidableEq R] in
private theorem gram_energy (U : Matrix (Bool × R) R ℝ) :
    (∑ i, ∑ j, ((U * Uᴴ) i j)^2) = trace ((Uᴴ * U) * (Uᴴ * U)) := by
  rw [frob_sq_as_trace (posSemidef_self_mul_conjTranspose U).isHermitian,
    ← Matrix.mul_assoc, trace_mul_cycle, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- For two PSD matrices `A ± B`, reconstruct either as a weighted evaluation of
a common Gram matrix. The excess squared Frobenius cost is controlled by `B`. -/
theorem exists_local_gram (A B : Matrix R R ℝ)
    (hp : (A + B).PosSemidef) (hm : (A - B).PosSemidef)
    (w : ℝ) (hw : 1 ≤ w) :
    ∃ W : Matrix (Bool × R) (Bool × R) ℝ, W.PosSemidef ∧
      (∀ (e : Bool) (i j : R),
        (∑ s : Bool, ∑ t : Bool, coeff w s e * coeff w t e * W (s, i) (t, j)) =
          A i j + (if e then -1 else 1) * B i j) ∧
      (∑ i, ∑ j, (W i j)^2) ≤ (∑ i, ∑ j, (A i j)^2) +
        ((w^4-1)/2) * (∑ i, ∑ j, (B i j)^2) := by
  let X := CFC.sqrt (A + B)
  let Y := CFC.sqrt (A - B)
  have hX : X.PosSemidef := (CFC.sqrt_nonneg (A + B)).posSemidef
  have hY : Y.PosSemidef := (CFC.sqrt_nonneg (A - B)).posSemidef
  let a := (2⁻¹ : ℝ) • (X + Y)
  let b := (2⁻¹ : ℝ) • (X - Y)
  have ha : a.IsHermitian := (hX.isHermitian.add hY.isHermitian).smul (by simp [IsSelfAdjoint])
  have hb : b.IsHermitian := (hX.isHermitian.sub hY.isHermitian).smul (by simp [IsSelfAdjoint])
  have hap : a + b = X := by
    ext i j
    simp only [a, b, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have ham : a - b = Y := by
    ext i j
    simp only [a, b, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hP : (a + b) * (a + b) = A + B := by rw [hap, ← sq]; exact CFC.sq_sqrt _ hp.nonneg
  have hM : (a - b) * (a - b) = A - B := by rw [ham, ← sq]; exact CFC.sq_sqrt _ hm.nonneg
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul] at hP hM
  have hAB (i j : R) : (a * a + b * b) i j = A i j ∧ (a * b + b * a) i j = B i j := by
    have h₁ := congrArg (fun Z : Matrix R R ℝ => Z i j) hP
    have h₂ := congrArg (fun Z : Matrix R R ℝ => Z i j) hM
    simp only [Matrix.add_apply, Matrix.sub_apply] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁, h₂]
  have hA : a * a + b * b = A := Matrix.ext fun i j => (hAB i j).1
  have hB : a * b + b * a = B := Matrix.ext fun i j => (hAB i j).2
  refine ⟨stack a b w * (stack a b w)ᴴ,
    posSemidef_self_mul_conjTranspose _, ?_, ?_⟩
  · intro e i j
    rw [eval_stack a b w hw ha hb, hA, hB]
  · have hAH : A.IsHermitian := by
      rw [← hA, Matrix.IsHermitian, conjTranspose_add, conjTranspose_mul,
        conjTranspose_mul, ha.eq, hb.eq]
    have hBH : B.IsHermitian := by
      rw [← hB, Matrix.IsHermitian, conjTranspose_add, conjTranspose_mul,
        conjTranspose_mul, ha.eq, hb.eq, add_comm]
    rw [gram_energy, stack_sq a b w ha hb, frob_sq_as_trace hAH, frob_sq_as_trace hBH,
      ← hA, ← hB]
    exact trace_square_bound a b ha hb (hap.symm ▸ hX) (ham.symm ▸ hY) w hw

end Cslib.Communication.SoS
