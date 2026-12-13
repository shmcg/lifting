/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import Lifting.SoS.Squares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positivity and bounded Walsh moments for sum of squares

An SoS witness is bounded on the characters through its degree. Extend by
zero on all other characters to compare its gap with the Fourier norm of
the error of a sum of squares.
-/

public section

namespace Cslib.Communication.SoS

open Finset Cslib.BitString
open scoped BigOperators symmDiff

variable {n k : ℕ} {Λ : ((Fin n → Bool) → ℝ) →ₗ[ℝ] ℝ}

-- Split a character into two of degree at most k-1. Testing their sum and difference
-- gives both signs of the desired moment bound.
private theorem moment_bound (hk : 0 < k) (hΛ : Λ 1 = 1)
    (hpos : ∀ p, totalDegree p < k → 0 ≤ Λ (p * p))
    (S : Finset (Fin n)) (hS : #S ≤ 2 * (k - 1)) : |Λ (chi ℝ S)| ≤ 1 := by
  obtain ⟨A, hAS, hA⟩ := exists_subset_card_eq (min_le_left #S (k - 1))
  let B := S \ A
  have hB : #B = #S - #A := card_sdiff_of_subset hAS
  have ha : chi ℝ A ∈ lowDegree ℝ (Fin n) (k - 1) :=
    lowDegree_mono (by omega : #A ≤ k - 1) (chi_mem_lowDegree A)
  have hb : chi ℝ B ∈ lowDegree ℝ (Fin n) (k - 1) :=
    lowDegree_mono (by omega : #B ≤ k - 1) (chi_mem_lowDegree B)
  have hab : chi ℝ A * chi ℝ B = chi ℝ S := by
    ext x
    rw [Pi.mul_apply, ← chi_union (show Disjoint A B from disjoint_sdiff),
      union_sdiff_of_subset hAS]
  have hsq (T : Finset (Fin n)) : chi ℝ T * chi ℝ T = 1 :=
    funext fun x => chi_mul_self T x
  have ha' := hpos _ (lt_of_le_of_lt
    (totalDegree_le_of_mem_lowDegree (Submodule.add_mem _ ha hb)) (by omega : k - 1 < k))
  have hb' := hpos _ (lt_of_le_of_lt
    (totalDegree_le_of_mem_lowDegree (Submodule.sub_mem _ ha hb)) (by omega : k - 1 < k))
  simp only [add_mul, mul_add, sub_mul, mul_sub, hsq, mul_comm (chi ℝ B) (chi ℝ A), hab,
    map_add, map_sub, hΛ] at ha' hb'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The moment functional can be made bounded on every character without changing its
value through degree `2 * (k - 1)` or its positivity on squares of degree-`< k` functions. -/
theorem exists_bounded_extension (hk : 0 < k) (hΛ : Λ 1 = 1)
    (hpos : ∀ p, totalDegree p < k → 0 ≤ Λ (p * p)) :
    ∃ Γ : ((Fin n → Bool) → ℝ) →ₗ[ℝ] ℝ,
      (∀ f, totalDegree f ≤ 2 * (k - 1) → Γ f = Λ f) ∧
      (∀ S, |Γ (chi ℝ S)| ≤ 1) ∧ (∀ p, totalDegree p < k → 0 ≤ Γ (p * p)) := by
  let c (S : Finset (Fin n)) : ℝ := if #S ≤ 2 * (k - 1) then Λ (chi ℝ S) else 0
  let Γ := ∑ S, c S • fourierCoeffₗ S
  have heq (f : (Fin n → Bool) → ℝ) (hf : totalDegree f ≤ 2 * (k - 1)) :
      Γ f = Λ f := by
    have hf' : ∑ S, fourierCoeff f S • chi ℝ S = f := by
      ext x
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using sum_fourierCoeff_mul_chi f x
    suffices Γ f = Λ (∑ S, fourierCoeff f S • chi ℝ S) by rwa [hf'] at this
    simp only [Γ, c, LinearMap.sum_apply, LinearMap.smul_apply, fourierCoeffₗ_apply,
      map_sum, map_smul, smul_eq_mul]
    refine sum_congr rfl fun S _ => ?_
    split
    · exact mul_comm _ _
    · rename_i hS
      rw [fourierCoeff_eq_zero_of_mem_lowDegree (mem_lowDegree_totalDegree f)
        (hf.trans_lt (not_le.mp hS)), zero_mul, zero_mul]
  refine ⟨Γ, heq, ?_, ?_⟩
  · intro S
    have hΓ : Γ (chi ℝ S) = c S := by
      simp [Γ, LinearMap.sum_apply, mul_ite]
    rw [hΓ]
    unfold c
    split
    · exact moment_bound hk hΛ hpos S ‹_›
    · simp
  · intro p hp
    rw [heq]
    · exact hpos _ hp
    · exact (totalDegree_le_of_mem_lowDegree
        (mul_mem_lowDegree (mem_lowDegree_totalDegree p) (mem_lowDegree_totalDegree p))).trans
          (by omega)

/-- A normalized functional positive on squares of degree below the cutoff
bounds the Fourier distance from any sum of such squares. -/
theorem IsSumOfSquares.gap {s f : (Fin n → Bool) → ℝ} (hs : IsSumOfSquares k s)
    (hk : 0 < k) (hf : totalDegree f ≤ 2 * (k - 1)) (hΛ : Λ 1 = 1)
    (hpos : ∀ p, totalDegree p < k → 0 ≤ Λ (p * p)) :
    -Λ f ≤ ∑ D, |fourierCoeff (f - s) D| := by
  obtain ⟨Γ, he, hb, hp⟩ := exists_bounded_extension hk hΛ hpos
  have hΓs : 0 ≤ Γ s := by
    obtain ⟨I, _, p, hdeg, hsq⟩ := hs
    have hs' : s = ∑ i, p i * p i := by
      ext z
      simp only [hsq, Finset.sum_apply, Pi.mul_apply, sq]
    rw [hs', map_sum]
    exact sum_nonneg fun i _ => hp _ (hdeg i)
  have h : ∑ D, fourierCoeff (f - s) D • chi ℝ D = f - s := by
    ext z
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using sum_fourierCoeff_mul_chi (f - s) z
  calc
    -Λ f ≤ -Γ (f - s) := by rw [map_sub, he f hf]; linarith
    _ ≤ |Γ (f - s)| := neg_le_abs _
    _ = |Γ (∑ D, fourierCoeff (f - s) D • chi ℝ D)| := by rw [h]
    _ ≤ _ := by
      rw [map_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D _ => ?_)
      rw [map_smul, smul_eq_mul, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hb _)

end Cslib.Communication.SoS
