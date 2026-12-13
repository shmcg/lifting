/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import Lifting.SoS.Basic

/-!
# Masked Index and the Walsh expansion of the output average

With addresses fixed, a uniform table and a prescribed output determine the mask.
Averaging first over the mask instead reveals the Fourier coefficient of Alice's
factor at the symmetric difference of the two Gram indices.
-/

public section

namespace Cslib.Communication.SoS

open Finset Cslib.BitString
open scoped BigOperators symmDiff

variable {m n : ℕ} {R : Type} [Fintype R]

/-- Masked Index, applied in parallel to all blocks. Boolean addition is XOR. -/
@[expose] def maskedIndex (a : Fin n → Fin m) (b : Fin n → Bool)
    (x : Fin n → Fin m → Bool) : Fin n → Bool :=
  fun i => b i + x i (a i)

/-- Conditional average on an output fiber, with the address word fixed. -/
@[expose] noncomputable def maskAverage (a : Fin n → Fin m)
    (H : (Fin n → Bool) → (Fin n → Fin m → Bool) → ℝ) (z : Fin n → Bool) : ℝ :=
  𝔼 x, H (fun i => x i (a i) + z i) x

theorem maskAverage_lift (a : Fin n → Fin m) (f : (Fin n → Bool) → ℝ) :
    maskAverage a (fun b x => f (maskedIndex a b x)) = f := by
  funext z
  have he (x : Fin n → Fin m → Bool) :
      maskedIndex a (fun i => x i (a i) + z i) x = z := by
    funext i
    simp only [maskedIndex, Bool.add_eq_xor]
    cases x i (a i) <;> cases z i <;> rfl
  simp only [maskAverage, he, Fintype.expect_const]

theorem maskAverage_eq_selected (a : Fin n → Fin m)
    (H : (Fin n → Bool) → (Fin n → Fin m → Bool) → ℝ) (z : Fin n → Bool) :
    maskAverage a H z = 𝔼 b, selected a (b + z) (H b) := by
  unfold maskAverage selected
  rw [expect_comm (f := fun b x =>
    (∏ i, if x i (a i) = (b + z) i then (2 : ℝ) else 0) * H b x)]
  refine expect_congr rfl fun x _ => ?_
  let b₀ := fun i => x i (a i) + z i
  have h (b : Fin n → Bool) : (∀ i ∈ univ, x i (a i) = (b + z) i) ↔ b = b₀ := by
    simp only [mem_univ, forall_true_left, funext_iff, b₀, Pi.add_apply]
    apply forall_congr'
    intro i
    cases x i (a i) <;> cases b i <;> cases z i <;> decide
  simp only [Fintype.expect_eq_sum_div_card, prod_ite_zero, h, prod_const, card_univ,
    Fintype.card_fin, ite_mul, zero_mul, Fintype.sum_ite_eq', Fintype.card_fun,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  change H b₀ x = _
  field_simp

private theorem trace_selected (a : Fin n → Fin m) (u : Fin n → Bool)
    (P : Matrix R R ℝ) (Q : (Fin n → Fin m → Bool) → Matrix R R ℝ)
    (hP : P.PosSemidef) :
    selected a u (fun x => (P * Q x).trace) =
      ∑ i, ∑ j, P i j * selected a u (fun x => Q x i j) := by
  simp only [selected, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.mul_sum, expect_sum_comm, mul_expect]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => expect_congr rfl fun x _ => ?_
  rw [show P j i = P i j by simpa using hP.isHermitian.apply i j]
  ring

private theorem swap_pairs {I J : Type} [Fintype I] [Fintype J] (g : I → I → J → J → ℝ) :
    (∑ i, ∑ j, ∑ S, ∑ T, g i j S T) = ∑ S, ∑ T, ∑ i, ∑ j, g i j S T := by
  simpa only [Fintype.sum_prod_type] using
    (sum_comm (s := univ) (t := univ)
      (f := fun a : I × I => fun b : J × J => g a.1 a.2 b.1 b.2))

private theorem mask_term (g : (Fin n → Bool) → ℝ) (w c : ℝ)
    (S T : Finset (Fin n)) (z : Fin n → Bool) :
    (𝔼 b, g b * (((1 / w) ^ S.card * chi ℝ S (b + z)) *
      ((1 / w) ^ T.card * chi ℝ T (b + z)) * c)) =
    c * ((1 / w) ^ S.card * (1 / w) ^ T.card * fourierCoeff g (S ∆ T)) *
      chi ℝ (S ∆ T) z := by
  simp only [fourierCoeff, mul_expect, expect_mul, chi_add, ← chi_mul_chi]
  refine expect_congr rfl fun b _ => ?_
  ring

/-- Pair a weighted Gram representation with the mask-dependent row factor. -/
theorem GramRep.test {w : ℝ} {Q : (Fin n → Fin m → Bool) → Matrix R R ℝ}
    {W : (Fin n → Fin m) → Matrix (Finset (Fin n) × R) (Finset (Fin n) × R) ℝ}
    (h : GramRep w Q W) (a : Fin n → Fin m)
    (P : (Fin n → Bool) → Matrix R R ℝ) (hP : ∀ b, (P b).PosSemidef)
    (Λ : ((Fin n → Bool) → ℝ) →ₗ[ℝ] ℝ) :
    Λ (maskAverage a (fun b x => (P b * Q x).trace)) =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n), ∑ i, ∑ j,
        W a (S,i) (T,j) * (((1/w)^S.card * (1/w)^T.card *
          fourierCoeff (fun b => P b i j) (S ∆ T)) * Λ (chi ℝ (S ∆ T))) := by
  have he : maskAverage a (fun b x => (P b * Q x).trace) =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n), ∑ i, ∑ j,
        (W a (S,i) (T,j) * ((1/w)^S.card * (1/w)^T.card *
          fourierCoeff (fun b => P b i j) (S ∆ T))) • chi ℝ (S ∆ T) := by
    funext z
    rw [maskAverage_eq_selected]
    simp only [trace_selected _ _ _ _ (hP _), ← h.2.1, Finset.mul_sum,
      expect_sum_comm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [swap_pairs]
    refine sum_congr rfl fun S _ => sum_congr rfl fun T _ =>
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    exact mask_term (fun b => P b i j) _ _ _ _ _
  rw [he]
  simp only [map_sum, map_smul, smul_eq_mul, mul_assoc]

end Cslib.Communication.SoS
