/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import Lifting.SoS.Error
public import Lifting.SoS.Normalize
public import Lifting.SoS.Positive
public import Lifting.SoS.Split
public import Lifting.SoS.Tensor
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Lifting sum of squares to PSD rank

For the masked selector with m addresses, a PSD factorization in dimension r
gives an approximation of the fiber average by squares of degree below k.
The error estimate is in Fourier ℓ₁. The gap theorem applies this approximation
to a normalized functional positive on squares. In particular a linear
degree bound requires only a constant number of addresses.
-/

public section

namespace Cslib.Communication.SoS

open Finset Cslib.BitString
open scoped BigOperators

variable {m n k : ℕ} {R : Type} [Fintype R] [DecidableEq R] {M : ℝ}

private theorem weight_exists (m : ℕ) :
    ∃ w : ℝ, 1 ≤ w ∧ w ^ 4 = 2 * (m : ℝ) + 1 := by
  let L := Real.sqrt (2 * (m : ℝ) + 1)
  have hL : 1 ≤ L := Real.one_le_sqrt.mpr (by simp)
  refine ⟨Real.sqrt L, Real.one_le_sqrt.mpr hL, ?_⟩
  rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (zero_le_one.trans hL)]
  exact Real.sq_sqrt (by positivity)

/-- Specializing the error factor at t = 4 gives exponential decay for m k ≥ 16 n. -/
theorem factor_four_le (h : 16 * n ≤ m * k) :
    (1 / 4 : ℝ) ^ k * (1 + 4 ^ 2 / (2 * (m : ℝ) + 1)) ^ n ≤ (1 / 2 : ℝ) ^ k := by
  obtain ⟨w, _, hw⟩ := weight_exists m
  simpa only [hw] using tail_factor_le w hw h

variable [NeZero m]

/-- The Fourier approximation theorem for an arbitrary matrix admitting a PSD factorization.
The sum of squares is on the outer cube, and its degree cutoff applies before squaring. -/
theorem maskedIndex_approximation
    (hk : 0 < k) (t : ℝ) (ht : 1 ≤ t) (hM : 0 ≤ M)
    (H : (Fin n → Fin m) → (Fin n → Bool) → (Fin n → Fin m → Bool) → ℝ)
    (hb : ∀ a b x, H a b x ≤ M)
    (P : (Fin n → Fin m) → (Fin n → Bool) → Matrix R R ℝ)
    (Q : (Fin n → Fin m → Bool) → Matrix R R ℝ)
    (hP : ∀ a b, (P a b).PosSemidef) (hQ : ∀ x, (Q x).PosSemidef)
    (hfac : ∀ a b x, (P a b * Q x).trace = H a b x) :
    ∃ s, IsSumOfSquares k s ∧ (∑ D, |fourierCoeff ((𝔼 a, maskAverage a (H a)) - s) D|)^2 ≤
      ((1/t)^k * (1 + t^2/(2*(m:ℝ)+1))^n) * ((Fintype.card R : ℝ) * M)^2 := by
  obtain ⟨w, hw, hw4⟩ := weight_exists m
  obtain ⟨A, B, hA, hB, hAB, hnorm⟩ := normalize (Function.uncurry P) Q M hM
    (fun p => hP p.1 p.2) hQ (fun p x => (hfac p.1 p.2 x).trans_le (hb _ _ _))
  rw [Fintype.expect_prod_type] at hnorm
  obtain ⟨W, hW⟩ := GramSplit.tensor (gram_split w hw hw4) B hB
  let U := Function.curry A
  have hu (a b) : (U a b).PosSemidef := hA (a, b)
  have he (a) : (fun b x => (U a b * B x).trace) = H a :=
    funext fun b => funext fun x => (hAB (a, b) x).trans (hfac a b x)
  refine ⟨𝔼 a, principal k w (W a) (U a), isSumOfSquares_expect
    (fun a => principal_sos hk w (W a) (U a) (hW.1 a) (hu a)), ?_⟩
  have herr := hW.fourier_error hw t ht U hu k
  simp_rw [he, hw4] at herr
  exact herr.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))

/-- A degree-`2(k-1)` SoS witness with gap δ forces `2^k δ² ≤ (r M)²`
for every real PSD factorization of the masked lift in dimension r. -/
theorem maskedIndex_lower_bound {f : (Fin n → Bool) → ℝ} {δ : ℝ}
    (hk : 0 < k) (hm : 16 * n ≤ m * k) (hf : totalDegree f ≤ 2 * (k - 1))
    (hM : 0 ≤ M) (hb : ∀ z, f z ≤ M)
    (Λ : ((Fin n → Bool) → ℝ) →ₗ[ℝ] ℝ) (hΛ : Λ 1 = 1)
    (hpos : ∀ p, totalDegree p < k → 0 ≤ Λ (p * p))
    (hδ : 0 ≤ δ) (hgap : Λ f ≤ -δ)
    (P : (Fin n → Fin m) → (Fin n → Bool) → Matrix R R ℝ)
    (Q : (Fin n → Fin m → Bool) → Matrix R R ℝ)
    (hP : ∀ a b, (P a b).PosSemidef) (hQ : ∀ x, (Q x).PosSemidef)
    (hfac : ∀ a b x, (P a b * Q x).trace = f (maskedIndex a b x)) :
    2 ^ k * δ ^ 2 ≤ ((Fintype.card R : ℝ) * M) ^ 2 := by
  obtain ⟨s, hs, herr⟩ := maskedIndex_approximation hk 4 (by norm_num) hM
    (fun a b x => f (maskedIndex a b x)) (fun _ _ _ => hb _) P Q hP hQ hfac
  simp only [maskAverage_lift, Fintype.expect_const] at herr

  have hbound : δ ^ 2 ≤ (1/2 : ℝ)^k * ((Fintype.card R : ℝ) * M)^2 :=
    (pow_le_pow_left₀ hδ ((le_neg.mp hgap).trans (hs.gap hk hf hΛ hpos)) 2).trans
      (herr.trans (mul_le_mul_of_nonneg_right (factor_four_le hm) (sq_nonneg _)))
  calc
    _ ≤ 2 ^ k * ((1/2 : ℝ)^k * ((Fintype.card R : ℝ) * M)^2) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

end Cslib.Communication.SoS
