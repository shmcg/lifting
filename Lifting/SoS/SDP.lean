/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import Lifting.SoS.Max3XOR
public import Lifting.SoS.Closed
public import Lifting.SoS.Separation

/-!
# Common semidefinite relaxations for Max 3-XOR

The feasible region is an affine slice of a real PSD cone. Each instance has
an affine objective on this common region. Separation gives arbitrarily good
factorizations of any finite slack matrix, with one extra dimension for constants.
Closedness of bounded PSD rank then gives the exact factorization required by
the lifting bound. This works even if the slice has no positive definite point.
-/

public section

namespace Cslib.Communication.SoS

open Finset Matrix Conical

variable {N : ℕ} {R : Type} {r : ℝ}

/-- A single SDP encoding of all assignments, with an affine objective per instance.
A feasible objective value is at most `r` times some assignment's score, equivalently
at most `r` times the optimal score for nonnegative `r`. -/
structure IsXORSDP (L : AffineSubspace ℝ (Matrix R R ℝ))
    (V : (Fin N → Bool) → Matrix R R ℝ) (r : ℝ) : Prop where
  /-- Every assignment has a PSD encoding in the common affine space. -/
  points : ∀ y, (V y).PosSemidef ∧ V y ∈ L
  /-- Each instance has an affine objective realizing its score and approximation bound. -/
  objectives : ∀ M : ℕ, 0 < M → ∀ T : Fin M → Finset (Fin N), (∀ i, (T i).card = 3) →
    ∀ b : Fin M → Bool, ∃ (A : Matrix R R ℝ →ₗ[ℝ] ℝ) (d : ℝ),
      (∀ y, A (V y) + d = score T b y) ∧
        ∀ Z ∈ L, Z.PosSemidef → ∃ y, A Z + d ≤ r * score T b y

private noncomputable def pad (A : Matrix R R ℝ) (b : ℝ) :
    Matrix (R ⊕ Unit) (R ⊕ Unit) ℝ :=
  fromBlocks A 0 0 (b • (1 : Matrix Unit Unit ℝ))

variable [Fintype R]

private theorem pad_psd {A : Matrix R R ℝ} {b : ℝ} (ha : A.PosSemidef) (hb : 0 ≤ b) :
    (pad A b).PosSemidef := by
  have hD : (b • (1 : Matrix Unit Unit ℝ)).PosSemidef := PosSemidef.one.smul hb
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact ha.isHermitian.fromBlocks (by simp) hD.isHermitian
  · intro x
    rw [pad, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply]
    exact add_nonneg (ha.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
      (hD.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

private theorem pad_trace (A B : Matrix R R ℝ) (b : ℝ) :
    (pad A b * pad B 1).trace = (A * B).trace + b := by
  simp [pad, fromBlocks_multiply, trace_fromBlocks, trace_smul]

/-- Every finite matrix of valid slacks has a real PSD factorization using at most
one more dimension than the common SDP. -/
theorem IsXORSDP.factors {L : AffineSubspace ℝ (Matrix R R ℝ)}
    {V : (Fin N → Bool) → Matrix R R ℝ} (h : IsXORSDP L V r) :
    HasXORPSDFactors N (R ⊕ Unit) r := by
  classical
  intro X _ M hM T hT b c _ hc
  choose A d ha hv using fun x => h.objectives M hM (T x) (hT x) b
  have hvalid (x) (Z) (hL : Z ∈ L) (hZ : Z.PosSemidef) : A x Z + d x ≤ c := by
    obtain ⟨y, hy⟩ := hv x Z hL hZ
    exact hy.trans (hc x y)
  apply closed_psd_rank (R := R ⊕ Unit) (fun x y => c - score (T x) b y)
  intro ε hε
  choose P a hp hnn herr using fun x =>
    approx_slack L V (A x) (d x) c ε (fun y => (h.points y).1)
      (fun y => (h.points y).2) (hvalid x) hε
  refine ⟨fun x => pad (P x) (a x), fun y => pad (V y) 1,
    fun x => pad_psd (hp x) (hnn x), fun y => pad_psd (h.points y).1 zero_le_one, ?_⟩
  intro x y
  rw [pad_trace, ← ha x y]
  exact herr x y

/-- For any fixed improvement over factor two, every common semidefinite
relaxation of Max 3-XOR has exponential matrix dimension for all sufficiently
large numbers of variables. -/
theorem max3XOR_sdp_lower_bound {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∃ K N₀ : ℕ, 0 < K ∧ ∀ N : ℕ, N₀ ≤ N → ∀ {R : Type} [Fintype R]
      {L : AffineSubspace ℝ (Matrix R R ℝ)} {V : (Fin N → Bool) → Matrix R R ℝ},
        IsXORSDP L V (2 - ε) → 2 ^ (N / K) ≤ Fintype.card R := by
  obtain ⟨K, N₀, hK, h⟩ := max3XOR_psd_lower_bound he he'
  refine ⟨K * 2, max N₀ (K * 2), by omega, ?_⟩
  intro n hn I _ L V hSDP
  have hl := h n (le_trans (le_max_left _ _) hn) hSDP.factors
  rw [Fintype.card_sum, Fintype.card_unit] at hl
  have hd : 2 ≤ n / K := (Nat.le_div_iff_mul_le hK).mpr (by omega)
  rw [← Nat.div_div_eq_div_mul]
  have hlt := pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (show n / K / 2 < n / K by omega)
  omega

end Cslib.Communication.SoS
