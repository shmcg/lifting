/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalizing a positive semidefinite factorization

Maximize the determinant over the convex hull of the column factors and a small
positive multiple of the identity. The extra vertex ensures invertibility even
when the factors have a common kernel. A one-sided variation bounds the traces of
the transformed columns. The transformed row traces are bounded by convexity.
-/

public section

namespace Cslib.Communication.SoS

open Filter Topology Matrix Finset
open scoped MatrixOrder BigOperators

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The first-order term in the determinant at the identity is the trace. -/
private theorem trace_nonpos_of_det_le (A : Matrix R R ℝ)
    (h : ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) 1 → (1 + t • A).det ≤ 1) : A.trace ≤ 0 := by
  let p : Polynomial ℝ := (1 + (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C).det.divX.divX
  have ht : Tendsto (fun t : ℝ => A.trace + p.eval t * t) (𝓝[>] 0) (𝓝 A.trace) := by
    have hc : Continuous (fun t : ℝ => A.trace + p.eval t * t) :=
      continuous_const.add (p.continuous.mul continuous_id)
    simpa using ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  apply le_of_tendsto ht
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have hb := h t ht
  rw [Matrix.det_one_add_smul] at hb
  change 1 + A.trace * t + p.eval t * t ^ 2 ≤ 1 at hb
  apply le_of_mul_le_mul_right _ ht.1
  linarith

private theorem trace_nonneg_of_psd {P Q : Matrix R R ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace := by
  let E := CFC.sqrt P
  have hE : E.PosSemidef := (CFC.sqrt_nonneg P).posSemidef
  have hEE : E * E = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have h := (hQ.mul_mul_conjTranspose_same E).trace_nonneg
  rwa [hE.isHermitian.eq, Matrix.trace_mul_cycle, hEE] at h

/-- A PSD matrix has squared Frobenius norm at most the square of its trace. -/
theorem sum_sq_le_trace_sq {P : Matrix R R ℝ} (hP : P.PosSemidef) :
    (∑ i, ∑ j, (P i j) ^ 2) ≤ P.trace ^ 2 := by
  let E := CFC.sqrt P
  have hE : E.PosSemidef := (CFC.sqrt_nonneg P).posSemidef
  have hEE : E * E = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have hentry (i j : R) : P i j = ∑ k, E i k * E j k := by
    have h : E * Eᵀ = P := by
      rwa [← E.conjTranspose_eq_transpose_of_trivial, hE.isHermitian.eq]
    rw [← h, Matrix.mul_apply]
    rfl
  rw [sq, Matrix.trace, Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [diag_apply, diag_apply, hentry, hentry, hentry]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq univ (E i) (E j)

private theorem column_trace_bound {S : Set (Matrix R R ℝ)} (hc : Convex ℝ S)
    {A : Matrix R R ℝ} (hA : A ∈ S) (hmax : IsMaxOn Matrix.det S A)
    (hd : 0 < A.det) {E : Matrix R R ℝ} (hEE : E * E = A)
    (hE : IsUnit E.det) {Q : Matrix R R ℝ} (hQ : Q ∈ S) :
    (E⁻¹ * Q * E⁻¹).trace ≤ (Fintype.card R : ℝ) := by
  let D := E⁻¹ * Q * E⁻¹ - 1
  have hD : E * D * E = Q - A := by
    unfold D
    rw [mul_sub, sub_mul, mul_one, hEE, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hE, one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hE,
      mul_one]
  have ht : D.trace ≤ 0 := by
    apply trace_nonpos_of_det_le
    intro t ht
    have hmem : E * (1 + t • D) * E ∈ S := by
      rw [mul_add, add_mul, mul_one, hEE, Matrix.mul_smul, Matrix.smul_mul, hD, smul_sub]
      have hm := hc hA hQ (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
      rwa [sub_smul, one_smul, sub_add_eq_add_sub, add_sub_assoc] at hm
    have heq : A.det * (1 + t • D).det = (E * (1 + t • D) * E).det := by
      rw [← hEE, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
      ring
    apply le_of_mul_le_mul_left _ hd
    rw [heq, mul_one]
    exact hmax hmem
  rw [show D = E⁻¹ * Q * E⁻¹ - 1 from rfl, Matrix.trace_sub, Matrix.trace_one] at ht
  linarith

variable {X Y : Type} [Fintype X] [Fintype Y]

private theorem exists_maximizer (P : X → Matrix R R ℝ) (Q : Y → Matrix R R ℝ)
    (M : ℝ) (hM : 0 < M) (hQ : ∀ y, (Q y).PosSemidef)
    (hH : ∀ x y, (P x * Q y).trace ≤ M) :
    ∃ E : Matrix R R ℝ, E.IsHermitian ∧ IsUnit E.det ∧
      (∀ x, (E * P x * E).trace ≤ M) ∧
      (∀ y, (E⁻¹ * Q y * E⁻¹).trace ≤ (Fintype.card R : ℝ)) := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun x => (P x).trace).bddAbove
  let t := M / max B 1
  have hB' : (0 : ℝ) < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ht : 0 < t := div_pos hM hB'
  let base : Matrix R R ℝ := t • (1 : Matrix R R ℝ)
  have hb : base.PosDef := Matrix.PosDef.one.smul ht
  have hbase (x : X) : (P x * base).trace ≤ M := by
    unfold base
    rw [Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul]
    have hx : (P x).trace ≤ B := hB (Set.mem_range_self x)
    exact (mul_le_mul_of_nonneg_left (hx.trans (le_max_left B 1)) ht.le).trans_eq
      (div_mul_cancel₀ _ hB'.ne')
  let S := insert base (Set.range Q)
  have hfinite : S.Finite := (Set.finite_range Q).insert _
  have hmem : base ∈ convexHull ℝ S := subset_convexHull ℝ S (Set.mem_insert _ _)
  have hQmem (y : Y) : Q y ∈ convexHull ℝ S :=
    subset_convexHull ℝ S (Set.mem_insert_of_mem _ (Set.mem_range_self y))
  have hc : Continuous (Matrix.det : Matrix R R ℝ → ℝ) := continuous_id.matrix_det
  obtain ⟨A, hA, hmax⟩ := (hfinite.isCompact_convexHull ℝ).exists_isMaxOn
    ⟨base, hmem⟩ hc.continuousOn
  have hd : 0 < A.det := hb.det_pos.trans_le (hmax hmem)
  let good : Set (Matrix R R ℝ) :=
    {Z | Z.PosSemidef ∧ ∀ x, (P x * Z).trace ≤ M}
  have hsub : S ⊆ good := by
    rintro Z (rfl | ⟨y, rfl⟩)
    · exact ⟨hb.posSemidef, hbase⟩
    · exact ⟨hQ y, fun x => hH x y⟩
  have hconv : Convex ℝ good := by
    intro U hU V hV a b ha hbb hab
    refine ⟨(hU.1.smul ha).add (hV.1.smul hbb), fun x => ?_⟩
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hU.2 x) ha)
      (mul_le_mul_of_nonneg_left (hV.2 x) hbb)).trans_eq (by rw [← add_mul, hab, one_mul])
  have hgood : A ∈ good := convexHull_min hsub hconv hA
  let E := CFC.sqrt A
  have hEE : E * E = A := CFC.sqrt_mul_sqrt_self A hgood.1.nonneg
  have hE : IsUnit E.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    rw [← hEE, Matrix.det_mul, hz, mul_zero] at hd
    exact (lt_irrefl _ hd)
  refine ⟨E, (CFC.sqrt_nonneg A).posSemidef.isHermitian, hE, fun x => ?_, fun y =>
    column_trace_bound (convex_convexHull ℝ S) hA hmax hd hEE hE (hQmem y)⟩
  rw [Matrix.trace_mul_cycle, hEE, Matrix.trace_mul_comm]
  exact hgood.2 x

private theorem unchanged (E P Q : Matrix R R ℝ) (hE : IsUnit E.det) :
    ((E * P * E) * (E⁻¹ * Q * E⁻¹)).trace = (P * Q).trace := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (E * P),
    Matrix.mul_nonsing_inv _ hE, mul_one, Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hE, one_mul]

private theorem mean_frob_le {Z : Type} [Fintype Z] [Nonempty Z] (P : Z → Matrix R R ℝ)
    (hP : ∀ z, (P z).PosSemidef) (L : ℝ) (hL : ∀ z, (P z).trace ≤ L) :
    (𝔼 z, ∑ i, ∑ j, (P z i j) ^ 2) ≤ L ^ 2 := by
  apply expect_le univ_nonempty
  intro z _
  exact (sum_sq_le_trace_sq (hP z)).trans (pow_le_pow_left₀
    (hP z).trace_nonneg (hL z) 2)

/-- A uniform positive bound on the entries of a factored matrix gives
separate, pointwise trace bounds on both families of factors. -/
theorem normalize_trace
    (P : X → Matrix R R ℝ) (Q : Y → Matrix R R ℝ) (M : ℝ) (hM : 0 < M)
    (hP : ∀ x, (P x).PosSemidef) (hQ : ∀ y, (Q y).PosSemidef)
    (hH : ∀ x y, (P x * Q y).trace ≤ M) :
    ∃ (P' : X → Matrix R R ℝ) (Q' : Y → Matrix R R ℝ),
      (∀ x, (P' x).PosSemidef) ∧ (∀ y, (Q' y).PosSemidef) ∧
      (∀ x y, (P' x * Q' y).trace = (P x * Q y).trace) ∧
      (∀ x, (P' x).trace ≤ M) ∧ (∀ y, (Q' y).trace ≤ (Fintype.card R : ℝ)) := by
  obtain ⟨E, he, hunit, hp, hq⟩ := exists_maximizer P Q M hM hQ hH
  let P' (x : X) := E * P x * E
  let Q' (y : Y) := E⁻¹ * Q y * E⁻¹
  have hP' (x : X) : (P' x).PosSemidef := by
    simpa only [he.eq] using (hP x).mul_mul_conjTranspose_same E
  have hQ' (y : Y) : (Q' y).PosSemidef := by
    simpa only [he.inv.eq] using (hQ y).mul_mul_conjTranspose_same E⁻¹
  exact ⟨P', Q', hP', hQ', fun x y => unchanged E (P x) (Q y) hunit, hp, hq⟩

/-- A dimension-$r$ PSD factorization of a matrix with entries at most $M$ can be rebalanced,
without changing the matrix, so the two mean squared Frobenius norms have product
at most $(r M)^2$. -/
theorem normalize [Nonempty X] [Nonempty Y]
    (P : X → Matrix R R ℝ) (Q : Y → Matrix R R ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hP : ∀ x, (P x).PosSemidef) (hQ : ∀ y, (Q y).PosSemidef)
    (hH : ∀ x y, (P x * Q y).trace ≤ M) :
    ∃ (P' : X → Matrix R R ℝ) (Q' : Y → Matrix R R ℝ),
      (∀ x, (P' x).PosSemidef) ∧ (∀ y, (Q' y).PosSemidef) ∧
      (∀ x y, (P' x * Q' y).trace = (P x * Q y).trace) ∧
      (𝔼 x, ∑ i, ∑ j, (P' x i j) ^ 2) * (𝔼 y, ∑ i, ∑ j, (Q' y i j) ^ 2)
        ≤ ((Fintype.card R : ℝ) * M) ^ 2 := by
  rcases hM.eq_or_lt with hzero | hpos
  · subst M
    refine ⟨fun _ => 0, fun _ => 0, fun _ => .zero, fun _ => .zero, fun x y => ?_, ?_⟩
    · rw [zero_mul, Matrix.trace_zero]
      exact (trace_nonneg_of_psd (hP x) (hQ y)).antisymm (hH x y)
    · simp
  obtain ⟨P', Q', hP', hQ', heq, hp, hq⟩ := normalize_trace P Q M hpos hP hQ hH
  refine ⟨P', Q', hP', hQ', heq, ?_⟩
  exact (mul_le_mul (mean_frob_le P' hP' M hp) (mean_frob_le Q' hQ' _ hq)
    (expect_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (sq_nonneg _)).trans_eq (by rw [mul_pow, mul_comm])

end Cslib.Communication.SoS
