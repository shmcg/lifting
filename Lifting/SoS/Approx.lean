/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import Lifting.SoS.Lifting
import Mathlib.Tactic.Linarith

/-!
# Entrywise approximations to masked Index lifts

An approximation on every input remains accurate when averaged over a fiber.
The Fourier error from the Gram construction then bounds the distance to the
cone of sums of low-degree squares. No degree bound on the objective is needed.
-/

public section

namespace Cslib.Communication.SoS

open Finset Cslib.BitString
open scoped BigOperators

variable {m n k : ℕ} [NeZero m] {R : Type} [Fintype R] [DecidableEq R]

private theorem uniform_error_le (g : (Fin n → Bool) → ℝ) (z : Fin n → Bool) :
    |g z| ≤ ∑ D, |fourierCoeff g D| := by
  calc
    _ = |∑ D, fourierCoeff g D * chi ℝ D z| := by rw [sum_fourierCoeff_mul_chi]
    _ ≤ ∑ D, |fourierCoeff g D * chi ℝ D z| := abs_sum_le_sum_abs _ _
    _ = _ := by simp only [abs_mul, abs_chi, mul_one]

private theorem profile_error_le (H : (Fin n → Fin m) → (Fin n → Bool) →
    (Fin n → Fin m → Bool) → ℝ) (f : (Fin n → Bool) → ℝ) (ξ : ℝ)
    (h : ∀ a b x, |f (maskedIndex a b x) - H a b x| ≤ ξ) (z : Fin n → Bool) :
    |f z - (𝔼 a, maskAverage a (H a)) z| ≤ ξ := by
  rw [expect_apply]
  have he : f z - (𝔼 a, maskAverage a (H a) z) =
      𝔼 a, (f z - maskAverage a (H a) z) := by
    rw [expect_sub_distrib, Fintype.expect_const]
  rw [he]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun a _ => ?_)
  rw [← congrFun (maskAverage_lift a f) z, maskAverage, maskAverage, ← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun x _ => h a _ x)

/-- A uniform gap from sums of low-degree squares lifts to an exponential bound
on PSD factorization dimension, allowing entrywise error up to the gap. -/
theorem maskedIndex_approx_lower_bound {f : (Fin n → Bool) → ℝ} {δ ξ M : ℝ}
    (hk : 0 < k) (hm : 16 * n ≤ m * k) (hM : 0 ≤ M) (hb : ∀ z, f z ≤ M)
    (hξ : 0 ≤ ξ) (hδ : ξ ≤ δ)
    (hgap : ∀ s, IsSumOfSquares k s → ∃ z, δ ≤ |f z - s z|)
    (P : (Fin n → Fin m) → (Fin n → Bool) → Matrix R R ℝ)
    (Q : (Fin n → Fin m → Bool) → Matrix R R ℝ)
    (hP : ∀ a b, (P a b).PosSemidef) (hQ : ∀ x, (Q x).PosSemidef)
    (hfac : ∀ a b x, |f (maskedIndex a b x) - (P a b * Q x).trace| ≤ ξ) :
    2 ^ k * (δ - ξ) ^ 2 ≤ ((Fintype.card R : ℝ) * (M + ξ)) ^ 2 := by
  let H a b x := (P a b * Q x).trace
  have hH (a b x) : H a b x ≤ M + ξ := by
    unfold H
    linarith [(abs_le.mp (hfac a b x)).1, hb (maskedIndex a b x)]
  obtain ⟨s, hs, htail⟩ := maskedIndex_approximation hk 4 (by norm_num)
    (add_nonneg hM hξ) H hH P Q hP hQ (fun _ _ _ => rfl)
  obtain ⟨z, hz⟩ := hgap s hs
  let g := 𝔼 a, maskAverage a (H a)
  have hdist : δ - ξ ≤ |(g - s) z| := by
    rw [Pi.sub_apply]
    have he : |f z - g z| ≤ ξ := profile_error_le H f ξ hfac z
    linarith [abs_sub_le (f z) (g z) (s z)]
  have hle := pow_le_pow_left₀ (sub_nonneg.mpr hδ)
    (hdist.trans (uniform_error_le (g - s) z)) 2
  have hr := (hle.trans htail).trans (mul_le_mul_of_nonneg_right
    (factor_four_le hm) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 2 ^ k)).trans_eq ?_
  rw [← mul_assoc, ← mul_pow]
  norm_num

end Cslib.Communication.SoS
