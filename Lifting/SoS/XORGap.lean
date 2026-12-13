/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import CslibFrontier.Init
public import Lifting.Conical.XORLocal
import Lifting.Conical.XORExpansion
import Lifting.Conical.XORSigns
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum-of-squares gaps for expanding Max 3-XOR instances

The expansion used for the local probability gap also supplies a sum-of-squares
gap. On small Walsh characters, nonzero moments relate indices in the same
equivalence class. Their signs multiply along paths. Hence the moment matrix is
a direct sum of rank-one positive semidefinite matrices.
-/

public section

namespace Cslib.Communication.SoS

open Finset Cslib.BitString Cslib.Communication.Conical
open scoped BigOperators symmDiff

-- Remove one equivalence class at a time. The nonzero part of the row at a
-- chosen index generates a rank-one matrix supported on that class.
private theorem blocks_nonneg {ι : Type} (A : ι → ι → ℝ) (c : ι → ℝ) (s : Finset ι)
    (hd : ∀ i, A i i = 1) (hs : ∀ i j, A i j = A j i)
    (hc : ∀ a ∈ s, ∀ i ∈ s, ∀ j ∈ s, A a i ≠ 0 → A a j ≠ 0 → A i j = A a i * A a j) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * A i j := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    let t := s.filter fun i => A a i = 0
    have ht : t ⊂ s := filter_ssubset.mpr ⟨a, ha, by simp [hd]⟩
    have hrec := ih t ht (fun x hx i hi j hj => hc x (ht.1 hx) i (ht.1 hi) j (ht.1 hj))
    have hzero (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s)
        (hai : A a i ≠ 0) (haj : A a j = 0) : A i j = 0 := by
      by_contra hij
      apply mul_ne_zero (show A i a ≠ 0 by rwa [hs]) hij
      rw [← hc i hi a ha j hj (by rwa [hs]) hij, haj]
    have hsplit : (∑ i ∈ s, ∑ j ∈ s, c i * c j * A i j) =
        (∑ i ∈ s, c i * A a i) ^ 2 + ∑ i ∈ t, ∑ j ∈ t, c i * c j * A i j := by
      rw [sq, sum_mul_sum, show t = s.filter (fun i => A a i = 0) from rfl, sum_filter,
        ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hite (f : ι → ℝ) :
          (if A a i = 0 then ∑ j ∈ s, f j else 0) =
            ∑ j ∈ s, if A a i = 0 then f j else 0 := by
        rw [sum_ite_irrel, sum_const_zero]
      rw [sum_filter, hite]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      by_cases hai : A a i = 0
      · by_cases haj : A a j = 0
        · simp [hai, haj]
        · have hz : A i j = 0 := (hs i j).trans (hzero j hj i hi haj hai)
          simp [hai, haj, hz]
      · by_cases haj : A a j = 0
        · simp [hai, haj, hzero i hi j hj hai haj]
        · rw [ite_eq_right hai, add_zero, hc a ha i hi j hj hai haj]
          ring
    rw [hsplit]
    exact add_nonneg (sq_nonneg _) hrec

variable {N M k : ℕ}

private theorem xor_square_nonneg (T : Fin M → Finset (Fin N)) (b : Fin M → Bool)
    (h : ∀ S : Finset (Fin M), 0 < S.card → S.card ≤ 10 * (2 * k) →
      S.card < 5 * (boundary T S).card)
    (Λ : ((Fin N → Bool) → ℝ) →ₗ[ℝ] ℝ) (hΛ : Λ 1 = 1)
    (hm : ∀ S : Finset (Fin M), #S ≤ 5 * (2 * k) → Λ (chi ℝ (boundary T S)) = chi ℝ S b)
    (hr : ∀ A, Λ (chi ℝ A) ≠ 0 → ∃ S, #S ≤ 5 * (2 * k) ∧ boundary T S = A)
    (p : (Fin N → Bool) → ℝ) (hp : totalDegree p < k) : 0 ≤ Λ (p * p) := by
  let s := univ.filter (fun S : Finset (Fin N) => S.card < k)
  have hp' : ∑ S ∈ s, fourierCoeff p S • chi ℝ S = p := by
    rw [sum_subset (filter_subset _ _)]
    · ext x
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using sum_fourierCoeff_mul_chi p x
    intro S hS hn
    have hcard : k ≤ #S := not_lt.mp (fun hlt => hn (mem_filter.mpr ⟨hS, hlt⟩))
    rw [fourierCoeff_eq_zero_of_mem_lowDegree (mem_lowDegree_totalDegree p) (hp.trans_le hcard),
      zero_smul]
  have hprod (S U : Finset (Fin N)) : chi ℝ S * chi ℝ U = chi ℝ (S ∆ U) :=
    funext (chi_mul_chi S U)
  let A := fun S U => Λ (chi ℝ (S ∆ U))
  have hdiag (S) : A S S = 1 := by
    have he : chi ℝ (∅ : Finset (Fin N)) = 1 := by ext; simp
    simp [A, he, hΛ]
  have hsymm (S U) : A S U = A U S := by simp only [A, symmDiff_comm]
  have hc (R) (_ : R ∈ s) (S) (hS : S ∈ s) (U) (hU : U ∈ s)
      (hs : A R S ≠ 0) (hu : A R U ≠ 0) : A S U = A R S * A R U := by
    obtain ⟨I, hi, hI⟩ := hr (R ∆ S) hs
    obtain ⟨J, hj, hJ⟩ := hr (R ∆ U) hu
    have hb : boundary T (I ∆ J) = S ∆ U := by
      rw [boundary_symmDiff, hI, hJ, symmDiff_comm R S, symmDiff_assoc,
        symmDiff_symmDiff_cancel_left]
    have hsize : #(I ∆ J) ≤ 10 * (2 * k) :=
      (card_le_card symmDiff_subset_union).trans ((card_union_le I J).trans (by omega))
    have hsmall : #(I ∆ J) ≤ 5 * (2 * k) := by
      rcases Nat.eq_zero_or_pos #(I ∆ J) with he | hpos
      · omega
      have he := h _ hpos hsize
      rw [hb] at he
      have hs' := (mem_filter.mp hS).2
      have hu' := (mem_filter.mp hU).2
      have hsu : #(S ∆ U) ≤ #S + #U :=
        (card_le_card symmDiff_subset_union).trans (card_union_le S U)
      omega
    unfold A
    rw [← hI, ← hJ, ← hb, hm I hi, hm J hj, hm _ hsmall, chi_mul_chi]
  have hnon := blocks_nonneg A (fourierCoeff p) s hdiag hsymm hc
  conv_rhs => rw [← hp']
  simpa only [sum_mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    smul_eq_mul, mul_assoc, mul_left_comm, hprod, A] using hnon

/-- For every square-root degree cutoff `k > 0`, a Max 3-XOR instance on `K*k`
variables has a pseudoexpectation of value one but true optimum at most `1/2 + γ`.
The constant `K` depends only on `γ`. -/
theorem xor_sos_gap {γ : ℝ} (hγ : 0 < γ) :
    ∃ K : ℕ, 0 < K ∧ ∀ k : ℕ, 0 < k →
      ∃ M : ℕ, 0 < M ∧ ∃ (T : Fin M → Finset (Fin (K * k))) (b : Fin M → Bool),
        (∀ i, (T i).card = 3) ∧ (∀ z, score T b z ≤ 1 / 2 + γ) ∧
        ∃ Λ : ((Fin (K * k) → Bool) → ℝ) →ₗ[ℝ] ℝ, Λ 1 = 1 ∧
          (∀ p, totalDegree p < k → 0 ≤ Λ (p * p)) ∧ Λ (score T b) = 1 := by
  obtain ⟨D, hD, hs⟩ := exists_xor_signs hγ
  obtain ⟨C, hC, hT⟩ := exists_expanding_triples D hD
  refine ⟨3 * (C * 20), by positivity, ?_⟩
  intro k hk
  rw [show 3 * (C * 20) * k = 3 * (C * (10 * (2 * k))) by ring]
  let n := C * (10 * (2 * k))
  have hn : 1 ≤ n := Nat.mul_pos hC (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hk))
  have hM : 0 < D * n := Nat.mul_pos hD hn
  let : NeZero (D * n) := ⟨hM.ne'⟩
  obtain ⟨T, hcard, hexp⟩ := hT n hn
  obtain ⟨b, hval⟩ := hs n hn (predictedParity T)
  have hb (S : Finset (Fin (D * n))) (hS : 0 < S.card) (hsize : S.card ≤ 10 * (2 * k)) :
      S.card < 5 * (boundary T S).card := by
    have h := hexp S hS (Nat.mul_le_mul_left C hsize)
    exact lt_five_mul_card_boundary T S hcard (by omega)
  obtain ⟨Λ, hΛ, _, hscore, hm, hr⟩ := exists_xor_moments T b (by omega : 0 < 2 * k) hb
  exact ⟨D * n, hM, T, b, hcard, hval, Λ, hΛ, xor_square_nonneg T b hb Λ hΛ hm hr, hscore⟩

end Cslib.Communication.SoS
