/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import Lifting.SoS.Basic
public import Lifting.SoS.Local
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Averaging the one-coordinate Gram construction

The constant and singleton Fourier coefficients of a matrix-valued function
give the two conditional means for each address. Parseval bounds their total
squared Frobenius norm and pays for the weight in the local Gram construction.
-/

public section

namespace Cslib.Communication.SoS

open Finset Cslib.BitString
open scoped BigOperators

variable {m : ℕ} {R : Type}

private theorem degree_one_energy (f : (Fin m → Bool) → ℝ) :
    fourierCoeff f ∅ ^ 2 + (∑ a : Fin m, fourierCoeff f {a} ^ 2) ≤ 𝔼 x, f x ^ 2 := by
  let U := (univ : Finset (Fin m)).image (fun a => ({a} : Finset (Fin m)))
  have hU : ∅ ∉ U := by simp [U]
  rw [expect_sq_eq_sum_fourierCoeff_sq]
  calc
    _ = ∑ S ∈ insert ∅ U, fourierCoeff f S ^ 2 := by
      rw [sum_insert hU, sum_image Finset.singleton_injective.injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

private noncomputable def blockCoeff (Q : (Fin m → Bool) → Matrix R R ℝ)
    (S : Finset (Fin m)) : Matrix R R ℝ :=
  Matrix.of fun i j => fourierCoeff (fun x => Q x i j) S

private theorem blockCoeff_eval (Q : (Fin m → Bool) → Matrix R R ℝ)
    (a : Fin m) (e : Bool) (i j : R) :
    blockCoeff Q ∅ i j + (if e then -1 else 1) * blockCoeff Q {a} i j =
      𝔼 x, (if x a = e then (2 : ℝ) else 0) * Q x i j := by
  simp only [blockCoeff, Matrix.of_apply, fourierCoeff,
    chi_singleton, mul_expect, ← expect_add_distrib]
  refine expect_congr rfl fun x _ => ?_
  cases e <;> cases hx : x a <;> simp <;> ring

private theorem blockCoeff_psd (Q : (Fin m → Bool) → Matrix R R ℝ)
    (hQ : ∀ x, (Q x).PosSemidef) (a : Fin m) (e : Bool) :
    (blockCoeff Q ∅ + (if e then (-1 : ℝ) else 1) • blockCoeff Q {a}).PosSemidef := by
  let c (x : Fin m → Bool) := if x a = e then (2 : ℝ) else 0
  have he : blockCoeff Q ∅ + (if e then (-1 : ℝ) else 1) • blockCoeff Q {a} =
      ((Fintype.card (Fin m → Bool) : ℝ)⁻¹) • (∑ x, c x • Q x) := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, blockCoeff_eval,
      Fintype.expect_eq_sum_div_card, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, c, div_eq_inv_mul]
  rw [he]
  apply Matrix.PosSemidef.smul _ (by positivity)
  exact (Matrix.PosSemidef.addSubmonoid R ℝ).sum_mem fun x _ =>
    (hQ x).smul (show 0 ≤ c x by unfold c; split <;> norm_num)

private theorem blockCoeff_energy [Fintype R] (Q : (Fin m → Bool) → Matrix R R ℝ) :
    (∑ i, ∑ j, (blockCoeff Q ∅ i j) ^ 2) +
      (∑ a : Fin m, ∑ i, ∑ j, (blockCoeff Q {a} i j) ^ 2) ≤
      𝔼 x, ∑ i, ∑ j, (Q x i j) ^ 2 := by
  rw [sum_comm (s := (univ : Finset (Fin m))), ← sum_add_distrib,
    expect_sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm, ← sum_add_distrib, expect_sum_comm]
  exact sum_le_sum fun j _ => degree_one_energy (fun x => Q x i j)

/-- The local Gram weight is chosen so that averaging over addresses exactly cancels
the factor on the singleton Fourier energy. -/
theorem gram_split [NeZero m] (w : ℝ) (hw : 1 ≤ w) (hw4 : w ^ 4 = 2 * (m : ℝ) + 1) :
    GramSplit m w := by
  intro R _ _ Q hQ
  have hp (a : Fin m) : (blockCoeff Q ∅ + blockCoeff Q {a}).PosSemidef := by
    simpa using blockCoeff_psd Q hQ a false
  have hm (a : Fin m) : (blockCoeff Q ∅ - blockCoeff Q {a}).PosSemidef := by
    simpa [sub_eq_add_neg] using blockCoeff_psd Q hQ a true
  choose W hW using fun a => exists_local_gram _ _ (hp a) (hm a) w hw
  refine ⟨W, fun a => (hW a).1, ?_, ?_⟩
  · intro a e i j
    exact ((hW a).2.1 e i j).trans (blockCoeff_eval Q a e i j)
  · refine (expect_le_expect (s := univ) fun a _ => (hW a).2.2).trans ?_
    have hscale : (w ^ 4 - 1) / 2 = (m : ℝ) := by rw [hw4]; ring
    rw [expect_add_distrib, Fintype.expect_const, ← mul_expect, hscale]
    have hcard : (m : ℝ) = ((univ : Finset (Fin m)).card : ℝ) := by simp
    rw [hcard, card_mul_expect]
    exact blockCoeff_energy Q

end Cslib.Communication.SoS
