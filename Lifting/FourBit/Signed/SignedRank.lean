module

public import Lifting.FourBit.Signed.Signed
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Matrix-rank forms of signed recovery and the parity application. -/

@[expose] public section

noncomputable section

namespace FourBit.Signed
open SOSLift.Gadget
open scoped BigOperators

variable {n : ℕ}

open Finset in
theorem rank_decompose {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) :
    ∃ (u : Fin M.rank → X → ℝ) (v : Fin M.rank → Y → ℝ), ∀ x y, M x y = ∑ i, u i x * v i y := by
  classical
  rw [← M.finrank_span_range_col]
  let V := Submodule.span ℝ (Set.range M.col)
  let B := Module.finBasis ℝ V
  let c (y : Y) : V := ⟨M.col y, Submodule.subset_span (Set.mem_range_self y)⟩
  refine ⟨fun i => (B i).val, fun i y => B.repr (c y) i, ?_⟩
  intro x y
  have h := congrArg (fun z : V => (z.val : X → ℝ) x) (B.sum_repr (c y))
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h
  rw [Finset.sum_apply] at h
  simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using! h.symm

private lemma represent (M : Matrix (Word n) (Word n) ℝ) (hne : M ≠ 0) :
    Nonempty (Fin M.rank) ∧ ∃ U : Frame (Word n) (Fin M.rank), ∀ x y, M x y = score U x y := by
  obtain ⟨A,B,h⟩ := rank_decompose M
  constructor
  · by_contra he
    have : IsEmpty (Fin M.rank) := not_nonempty_iff.mp he
    apply hne
    ext x y
    simp only [h, Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply]
  · exact ⟨(fun x i => A i x, fun y i => B i y), h⟩

/-- Every nonzero real score matrix gives a sign-preserving realization in
its rank dimension, with an inverse-rank second moment and all Fourier bounds. -/
theorem matrixRecovery (M : Matrix (Word n) (Word n) ℝ) (hne : M ≠ 0) :
    ∃ V : Frame (Word n) (Fin M.rank), unitFrame V ∧
      (∀ x y, M x y ≠ 0 → 0 < M x y * score V x y) ∧
      (∀ x y, |score V x y| ≤ 1) ∧
      (1 ≤ (M.rank : ℝ) * 𝔼 z, recover (fun x y => (score V x y)^2) z) ∧
      ∀ k : ℕ, mass (recover (fun x y => (score V x y)^k)) ≤ 1 := by
  obtain ⟨hn,U,hu⟩ := represent M hne
  have := hn
  simpa only [hu, Fintype.card_fin] using signedRecovery U

/-- Matrix-rank form of the parity lower bound, including the empty mask. -/
theorem parityRank (s : Mask n) (M : Matrix (Word n) (Word n) ℝ)
    (h : ∀ x y, 0 < character s (word x y) * M x y) :
    (√2 : ℝ)^weight s ≤ M.rank := by
  have hne : M ≠ 0 := by
    intro hzero
    simpa [hzero] using h default default
  obtain ⟨hn,U,hu⟩ := represent M hne
  have := hn
  simp_rw [hu] at h
  simpa using parity s U h

/-- Signed recovery for a partial sign function, with zero outside the promise.
The promise is nonempty so that a realizing matrix is nonzero. -/
theorem matrixPair (f : Mask n → ℝ) (hf : ∀ z, f z ≠ 0 → f z = 1 ∨ f z = -1)
    (hne : ∃ z, f z ≠ 0) (M : Matrix (Word n) (Word n) ℝ)
    (h : ∀ x y, f (word x y) ≠ 0 → 0 < f (word x y) * M x y) :
    ∃ P Q : Mask n → ℝ, mass P ≤ 1 ∧ mass Q ≤ 1 ∧
      (1 ≤ (M.rank : ℝ) * 𝔼 z, Q z) ∧
      (∀ z, 0 ≤ Q z) ∧ ∀ z, f z ≠ 0 → Q z ≤ f z * P z := by
  obtain ⟨z,hz⟩ := hne
  have hm : M ≠ 0 := by
    intro hzero
    have h' := h (sampleWord default z default) default (by rwa [word_sampleWord])
    simp [hzero] at h'
  obtain ⟨hn,U,hu⟩ := represent M hm
  have := hn
  simp_rw [hu] at h
  simpa only [Fintype.card_fin] using twoMoments f hf U h

end FourBit.Signed
