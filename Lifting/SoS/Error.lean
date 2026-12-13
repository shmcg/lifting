/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import Lifting.SoS.Profile
public import Lifting.SoS.Tail

/-!
# Fourier error of the principal Gram block

The retained block uses characters indexed by sets of size less than `k` on both axes.
We test the discarded terms against any linear functional with bounded Walsh moments.
Choosing its moments to match the signs of the error gives a Fourier ℓ₁ estimate.
-/

public section

namespace Cslib.Communication.SoS

open Finset Cslib.BitString
open scoped BigOperators symmDiff

variable {m n k : ℕ} {R : Type} [Fintype R]

/-- The low-degree principal block after averaging over the mask. -/
@[expose] noncomputable def principal (k : ℕ) (w : ℝ)
    (W : Matrix (Finset (Fin n) × R) (Finset (Fin n) × R) ℝ)
    (P : (Fin n → Bool) → Matrix R R ℝ) : (Fin n → Bool) → ℝ :=
  ∑ S : Finset (Fin n), ∑ T : Finset (Fin n), ∑ i, ∑ j,
    (W (S,i) (T,j) * (if S.card < k ∧ T.card < k then
      ((1/w)^S.card * (1/w)^T.card * fourierCoeff (fun b => P b i j) (S ∆ T))
      else 0)) • chi ℝ (S ∆ T)

private noncomputable def discarded (k : ℕ) (w : ℝ)
    (P : (Fin n → Bool) → Matrix R R ℝ)
    (Λ : ((Fin n → Bool) → ℝ) →ₗ[ℝ] ℝ)
    (p q : Finset (Fin n) × R) : ℝ :=
  (if p.1.card < k ∧ q.1.card < k then 0 else
    (1/w)^p.1.card * (1/w)^q.1.card *
      fourierCoeff (fun b => P b p.2 q.2) (p.1 ∆ q.1)) *
    Λ (chi ℝ (p.1 ∆ q.1))

private theorem reindex {I J : Type} [Fintype I] [Fintype J]
    (g : I × J → I × J → ℝ) :
    (∑ p, ∑ q, g p q) = ∑ S, ∑ T, ∑ i, ∑ j, g (S,i) (T,j) := by
  simp only [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem discarded_sq (w t : ℝ) (hw : 1 ≤ w) (ht : 1 ≤ t)
    (P : (Fin n → Bool) → Matrix R R ℝ)
    (Λ : ((Fin n → Bool) → ℝ) →ₗ[ℝ] ℝ) (hb : ∀ S, |Λ (chi ℝ S)| ≤ 1) :
    (∑ p, ∑ q, discarded k w P Λ p q ^ 2) ≤
      ((1/t)^k * (1+t^2/w^4)^n) * (𝔼 b, ∑ i, ∑ j, (P b i j)^2) := by
  have hs (i j : R) :
      (∑ S, ∑ T, discarded k w P Λ (S,i) (T,j) ^ 2) ≤
        ((1/t)^k * (1+t^2/w^4)^n) * (𝔼 b, (P b i j)^2) := by
    refine le_trans ?_ (tail_bound (k := k) (fun b => P b i j) w t hw ht)
    refine sum_le_sum fun S _ => sum_le_sum fun T _ => ?_
    simp only [discarded]
    rw [sq_le_sq, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb _)
  simp only [Fintype.sum_prod_type, expect_sum_comm, Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  simp_rw [sum_comm (s := (univ : Finset (Finset (Fin n)))) (t := (univ : Finset R))]
  exact sum_le_sum fun j _ => hs i j

private theorem test_difference {w : ℝ} {Q : (Fin n → Fin m → Bool) → Matrix R R ℝ}
    {W : (Fin n → Fin m) → Matrix (Finset (Fin n) × R) (Finset (Fin n) × R) ℝ}
    (h : GramRep w Q W) (a : Fin n → Fin m)
    (P : (Fin n → Bool) → Matrix R R ℝ) (hP : ∀ b, (P b).PosSemidef)
    (Λ : ((Fin n → Bool) → ℝ) →ₗ[ℝ] ℝ) :
    Λ (maskAverage a (fun b x => (P b * Q x).trace) - principal k w (W a) P) =
      ∑ p, ∑ q, W a p q * discarded k w P Λ p q := by
  rw [map_sub, h.test a P hP Λ, reindex]
  simp only [principal, map_sum, map_smul, smul_eq_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun S _ => sum_congr rfl fun T _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [discarded]
  split <;> ring

private theorem mixed_cs {A I : Type} [Fintype A] [Fintype I] (u v : A → I → I → ℝ) :
    (𝔼 a, ∑ i, ∑ j, u a i j * v a i j)^2 ≤
      (𝔼 a, ∑ i, ∑ j, (u a i j)^2) * (𝔼 a, ∑ i, ∑ j, (v a i j)^2) := by
  simp only [Fintype.expect_eq_sum_div_card, div_pow, div_mul_div_comm, sq (Fintype.card A : ℝ)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simpa only [Fintype.sum_prod_type] using
    (sum_mul_sq_le_sq_mul_sq univ (fun p : A × I × I => u p.1 p.2.1 p.2.2)
      (fun p => v p.1 p.2.1 p.2.2))

private theorem matching_signs (f : (Fin n → Bool) → ℝ) :
    ∃ Λ : ((Fin n → Bool) → ℝ) →ₗ[ℝ] ℝ, (∀ S, |Λ (chi ℝ S)| ≤ 1) ∧
      Λ f = ∑ S, |fourierCoeff f S| := by
  let c (S : Finset (Fin n)) : ℝ := if 0 ≤ fourierCoeff f S then 1 else -1
  let Λ := ∑ S, c S • fourierCoeffₗ S
  refine ⟨Λ, fun S => ?_, ?_⟩
  · have h : Λ (chi ℝ S) = c S := by simp [Λ, LinearMap.sum_apply, mul_ite]
    rw [h]
    unfold c
    split <;> simp
  · simp only [Λ, LinearMap.sum_apply, LinearMap.smul_apply, fourierCoeffₗ_apply, smul_eq_mul]
    refine sum_congr rfl fun S _ => ?_
    unfold c
    split
    · next h => rw [abs_of_nonneg h, one_mul]
    · next h => rw [abs_of_neg (not_le.mp h), neg_one_mul]

private theorem test_expect {A : Type} [Fintype A]
    (Λ : ((Fin n → Bool) → ℝ) →ₗ[ℝ] ℝ) (g : A → (Fin n → Bool) → ℝ) :
    Λ (𝔼 a, g a) = 𝔼 a, Λ (g a) := by
  exact map_expect (Λ.restrictScalars ℚ≥0) g univ

/-- Testing against the signs of the final error gives a dimension-free
Fourier norm bound in terms of the two input energies. -/
theorem GramRep.fourier_error {w : ℝ}
    {Q : (Fin n → Fin m → Bool) → Matrix R R ℝ}
    {W : (Fin n → Fin m) → Matrix (Finset (Fin n) × R) (Finset (Fin n) × R) ℝ}
    (h : GramRep w Q W) (hw : 1 ≤ w) (t : ℝ) (ht : 1 ≤ t)
    (P : (Fin n → Fin m) → (Fin n → Bool) → Matrix R R ℝ)
    (hP : ∀ a b, (P a b).PosSemidef) (k : ℕ) :
    (∑ D, |fourierCoeff ((𝔼 a, maskAverage a (fun b x => (P a b * Q x).trace)) -
      (𝔼 a, principal k w (W a) (P a))) D|) ^ 2 ≤
      ((1/t)^k * (1+t^2/w^4)^n) *
        ((𝔼 a, 𝔼 b, ∑ i, ∑ j, (P a b i j)^2) * (𝔼 x, ∑ i, ∑ j, (Q x i j)^2)) := by
  let v := fun a => maskAverage a (fun b x => (P a b * Q x).trace)
  let u := fun a => principal k w (W a) (P a)
  obtain ⟨Λ, hb, he⟩ := matching_signs ((𝔼 a, v a) - (𝔼 a, u a))
  let C := (1/t)^k * (1+t^2/w^4)^n
  let D := fun a => discarded k w (P a) Λ
  have hD : (𝔼 a, ∑ p, ∑ q, D a p q ^ 2) ≤
      C * (𝔼 a, 𝔼 b, ∑ i, ∑ j, (P a b i j)^2) := by
    rw [mul_expect]
    exact expect_le_expect fun a _ => discarded_sq w t hw ht (P a) Λ hb
  have htst : Λ ((𝔼 a, v a) - (𝔼 a, u a)) = 𝔼 a, ∑ p, ∑ q, W a p q * D a p q := by
    rw [← expect_sub_distrib, test_expect]
    exact expect_congr rfl fun a _ => test_difference h a (P a) (hP a) Λ
  rw [← he, htst]
  refine (mixed_cs (fun a p q => W a p q) D).trans ?_
  rw [← mul_assoc, mul_comm _ (𝔼 x, ∑ i, ∑ j, (Q x i j)^2)]
  exact mul_le_mul h.2.2 hD
    (expect_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (expect_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

end Cslib.Communication.SoS
