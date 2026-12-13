/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import Lifting.SoS.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# A low-degree sum of squares from the principal Gram entries

For each mask the row factor and the weighted Gram representation have a PSD
entrywise product. Restricting the character vector to degrees below the cutoff
gives a quadratic form that can be expanded into squares of low-degree polynomials.
-/

public section

namespace Cslib.Communication.SoS

open Finset Cslib.BitString
open scoped BigOperators symmDiff MatrixOrder

variable {n k : ℕ}

/-- On the Boolean cube, a finite sum of squares of functions with degree less than `k`. -/
@[expose] def IsSumOfSquares (k : ℕ) (f : (Fin n → Bool) → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → (Fin n → Bool) → ℝ),
    (∀ i, totalDegree (p i) < k) ∧ (∀ z, f z = ∑ i, (p i z) ^ 2)

/-- Averaging sums of squares preserves the cutoff, even if the numbers of squares vary. -/
theorem isSumOfSquares_expect {A : Type} [Fintype A] {f : A → (Fin n → Bool) → ℝ}
    (h : ∀ a, IsSumOfSquares k (f a)) : IsSumOfSquares k (𝔼 a, f a) := by
  unfold IsSumOfSquares at h
  choose I hI p hp he using h
  let : ∀ a, Fintype (I a) := hI
  let c := (Fintype.card A : ℝ)⁻¹
  refine ⟨Σ a, I a, inferInstance, fun t => Real.sqrt c • p t.1 t.2, ?_, ?_⟩
  · intro t
    exact lt_of_le_of_lt (totalDegree_le_of_mem_lowDegree
      (Submodule.smul_mem _ _ (mem_lowDegree_totalDegree _))) (hp _ _)
  · intro z
    have hc : 0 ≤ c := by unfold c; positivity
    simp only [Finset.expect_apply, Fintype.expect_eq_sum_div_card, he,
      Fintype.sum_sigma, Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hc]
    rw [div_eq_inv_mul, Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]

-- Evaluate a PSD quadratic form on a vector of functions of degree less than k.
open Matrix in
private theorem isSumOfSquares_gram {I : Type} [Fintype I] [DecidableEq I]
    (hk : 0 < k) (M : Matrix I I ℝ) (hM : M.PosSemidef)
    (u : I → (Fin n → Bool) → ℝ) (hu : ∀ i, totalDegree (u i) < k) :
    IsSumOfSquares k (fun z => ∑ i, ∑ j, M i j * (u i z * u j z)) := by
  let V := CFC.sqrt M
  have hV : V.PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have hsq : V * V = M := by rw [← sq]; exact CFC.sq_sqrt M hM.nonneg
  refine ⟨I, inferInstance, fun r => ∑ i, V r i • u i, ?_, ?_⟩
  · intro r
    refine lt_of_le_of_lt (totalDegree_le_of_mem_lowDegree ?_) (by omega : k - 1 < k)
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact lowDegree_mono (Nat.le_sub_one_of_lt (hu i)) (mem_lowDegree_totalDegree _)
  · intro z
    have hentry (i j : I) : M i j = ∑ r, V r i * V r j := by
      rw [← hsq, Matrix.mul_apply]
      exact sum_congr rfl fun r _ => by
        rw [show V i r = V r i by simpa using hV.isHermitian.apply r i]
    simp only [hentry, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      sq, Finset.mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun j _ => by ring

/-- Averaging over independent masks, the principal Gram terms give a sum of squares.
The degree restriction only applies to the two Gram indices, not their symmetric difference. -/
theorem principal_sos {R : Type} [Fintype R] [DecidableEq R]
    (hk : 0 < k) (w : ℝ) (W : Matrix (Finset (Fin n) × R) (Finset (Fin n) × R) ℝ)
    (P : (Fin n → Bool) → Matrix R R ℝ) (hW : W.PosSemidef) (hP : ∀ b, (P b).PosSemidef) :
    IsSumOfSquares k (∑ S : Finset (Fin n), ∑ T : Finset (Fin n), ∑ i, ∑ j,
      (W (S, i) (T, j) * (if #S < k ∧ #T < k then
        ((1 / w) ^ #S * (1 / w) ^ #T * fourierCoeff (fun b => P b i j) (S ∆ T)) else 0)) •
          chi ℝ (S ∆ T)) := by
  let H (b : Fin n → Bool) := W.hadamard ((P b).submatrix Prod.snd Prod.snd)
  let u (b : Fin n → Bool) (p : Finset (Fin n) × R) :=
    if #p.1 < k then ((1 / w) ^ #p.1 * chi ℝ p.1 b) • chi ℝ p.1 else 0
  have hu (b : Fin n → Bool) (p : Finset (Fin n) × R) : totalDegree (u b p) < k := by
    unfold u
    split
    · exact lt_of_le_of_lt (totalDegree_le_of_mem_lowDegree
        (Submodule.smul_mem _ _ (chi_mem_lowDegree _))) ‹_›
    · exact lt_of_le_of_lt (totalDegree_le_of_mem_lowDegree
        (Submodule.zero_mem (lowDegree ℝ (Fin n) 0))) hk
  have hH (b : Fin n → Bool) : (H b).PosSemidef :=
    hW.hadamard ((hP b).submatrix Prod.snd)
  let g (b z : Fin n → Bool) := ∑ i, ∑ j, H b i j * (u b i z * u b j z)
  have hg (b : Fin n → Bool) : IsSumOfSquares k (g b) :=
    isSumOfSquares_gram hk _ (hH b) _ (hu b)
  refine Eq.mp (congrArg (IsSumOfSquares k) ?_) (isSumOfSquares_expect hg)
  funext z
  simp only [g, Finset.expect_apply, Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply,
    expect_sum_comm, smul_eq_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun T _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hS : #S < k <;> by_cases hT : #T < k <;>
    simp [u, H, hS, hT, Matrix.hadamard_apply, fourierCoeff, mul_expect, expect_mul]
  refine expect_congr rfl fun b _ => ?_
  simp only [← chi_mul_chi]
  ring

end Cslib.Communication.SoS
