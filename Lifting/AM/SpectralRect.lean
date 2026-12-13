/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.SpectralKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Rectangle estimates by successive centering

The one-coordinate transition has eigenvalue 1 on constants and (3p−1)/2
on centered functions. Orthogonality makes the energies telescope. Thus it
suffices to bound a signed linear test on powers of the second eigenvalue.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM.Spectral

open Finset

variable {m : ℕ}

/-- Nonconstant eigenvalue of the transition matrix. -/
def eig (p : ℝ) := (3*p - 1)/2

/-- The correlation of two real functions as a function of the match probability. -/
def corr (A B : Cube m → ℝ) (p : ℝ) : ℝ := avg p fun x y => A x * B y

private def energy (A : Cube m → ℝ) : ℝ := (∑ x, (A x)^2) / 3^m

private def prepend (i : Fin 3) (x : Cube m) : Cube (m+1) :=
  Fin.cons (α := fun _ => Fin 3) i x

private def mean (A : Cube (m+1) → ℝ) (x : Cube m) : ℝ :=
  (∑ i, A (prepend i x)) / 3

private def centered (A : Cube (m+1) → ℝ) (i : Fin 3) (x : Cube m) : ℝ :=
  A (prepend i x) - mean A x

private theorem cube_sum (f : Cube (m+1) → ℝ) :
    ∑ x, f x = ∑ x : Cube m, ∑ i, f (prepend i x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Fin 3)).sum_comp f, Fintype.sum_prod_type_right]
  rfl

private theorem joint_cons (x y : Cube m) (i j : Fin 3) (p : ℝ) :
    joint p (prepend i x) (prepend j y) = joint p x y * kernel p i j := by
  unfold joint
  rw [Fin.prod_univ_succ, mul_comm]
  simp [prepend]

private theorem one_coordinate (u v : Fin 3 → ℝ) (p : ℝ) :
    (∑ i, ∑ j, kernel p i j * (u i * v j)) =
      ((∑ i, u i) / 3) * ((∑ i, v i) / 3) +
      eig p * (∑ i, (u i - (∑ j, u j) / 3) * (v i - (∑ j, v j) / 3)) / 3 := by
  simp only [Fin.sum_univ_three, kernel, eig]
  norm_num
  ring

private theorem energy_step (A : Cube (m+1) → ℝ) :
    energy A = energy (mean A) + (∑ i, energy (centered A i))/3 := by
  have h (x : Cube m) :
      (∑ i, (A (prepend i x))^2) = 3 * (mean A x)^2 + ∑ i, (centered A i x)^2 := by
    simp only [centered, mean, Fin.sum_univ_three]
    ring
  unfold energy
  rw [cube_sum]
  simp_rw [h]
  rw [sum_add_distrib, ← mul_sum, sum_comm (f := fun x i => (centered A i x)^2),
    pow_succ]
  simp only [div_eq_mul_inv, ← sum_mul]
  ring

private theorem corr_step (A B : Cube (m+1) → ℝ) (p : ℝ) :
    corr A B p = corr (mean A) (mean B) p +
      eig p * (∑ i, corr (centered A i) (centered B i) p) / 3 := by
  unfold corr
  simp only [avg_eq]
  rw [cube_sum]
  have step (x : Cube m) :
      (∑ i, ∑ y, joint p (prepend i x) y * (A (prepend i x) * B y)) =
      ∑ y, joint p x y * (mean A x * mean B y +
        eig p * (∑ i, centered A i x * centered B i y) / 3) := by
    simp only [cube_sum, joint_cons, mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [← mul_sum]
    rw [one_coordinate]
    rfl
  simp_rw [step]
  simp only [mul_add, sum_add_distrib]
  congr 1
  simp only [Fin.sum_univ_three, mul_add, div_eq_mul_inv, add_mul, sum_add_distrib, mul_sum, sum_mul]
  simp only [mul_comm, mul_left_comm]

private def stepTest (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := L (fun p => eig p * f p)
  map_add' f g := by
    simp only [Pi.add_apply, mul_add]
    exact L.map_add (fun p => eig p * f p) (fun p => eig p * g p)
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show (fun p => eig p * (c * f p)) = c • (fun p => eig p * f p) by
      ext p
      simp [mul_left_comm]]
    simp

private theorem step_test_corr (A B : Cube (m+1) → ℝ) (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) :
    L (corr A B) = L (corr (mean A) (mean B)) +
      (∑ i, stepTest L (corr (centered A i) (centered B i))) / 3 := by
  let F (i : Fin 3) (p : ℝ) := eig p * corr (centered A i) (centered B i) p
  have h : corr A B = corr (mean A) (mean B) + (3:ℝ)⁻¹ • ∑ i, F i := by
    ext p
    simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [corr_step, ← mul_sum, div_eq_mul_inv, mul_comm _ (3:ℝ)⁻¹]
  rw [h, map_add, map_smul, map_sum, smul_eq_mul, div_eq_mul_inv, mul_comm (3:ℝ)⁻¹]
  rfl

private theorem energy_bound (A B : Cube m → ℝ) (L : (ℝ → ℝ) →ₗ[ℝ] ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hL : ∀ k : ℕ, k ≤ m → |L (fun p => eig p ^ k)| ≤ δ) :
    |L (corr A B)| ≤ δ * ((energy A + energy B) / 2) := by
  induction m generalizing L with
  | zero =>
    have small (f : Cube 0 → ℝ) : ∑ x, f x = f 0 := by
      rw [Fintype.sum_unique]
      exact congrArg f (Subsingleton.elim _ _)
    have he : corr A B = (A 0 * B 0) • (fun p => eig p ^ 0) := by
      ext p
      simp only [corr, avg_eq, small, joint, Pi.smul_apply, smul_eq_mul]
      simp
    have hb : |A 0 * B 0| ≤ (energy A + energy B) / 2 := by
      simp only [energy, small, pow_zero, div_one]
      apply abs_le.mpr
      constructor
      · nlinarith [sq_nonneg (A 0 + B 0)]
      · nlinarith [sq_nonneg (A 0 - B 0)]
    rw [he, map_smul, smul_eq_mul, abs_mul, mul_comm]
    exact mul_le_mul (hL 0 le_rfl) hb (abs_nonneg _) hδ
  | succ m ih =>
    have hs (k : ℕ) (hk : k ≤ m) : |stepTest L (fun p => eig p ^ k)| ≤ δ := by
      change |L (fun p => eig p * eig p ^ k)| ≤ δ
      simp_rw [← pow_succ']
      exact hL _ (Nat.succ_le_succ hk)
    rw [step_test_corr, energy_step, energy_step (A := B)]
    apply (abs_add_le _ _).trans
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    apply (add_le_add (ih (mean A) (mean B) L (fun k hk => hL k (by omega)))
      (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun i _ => ih (centered A i) (centered B i) (stepTest L) hs))
        (by norm_num : (0:ℝ) ≤ 3))).trans
    simp only [Fin.sum_univ_three]
    exact le_of_eq (by ring)

open scoped Classical in
theorem test_rect_le (a b : Cube m → Prop) (L : (ℝ → ℝ) →ₗ[ℝ] ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hL : ∀ k : ℕ, k ≤ m → |L (fun p => eig p ^ k)| ≤ δ) :
    |L (fun p => avg p (fun x y => if a x ∧ b y then 1 else 0))| ≤ δ := by
  let ind (f : Cube m → Prop) (x : Cube m) : ℝ := if f x then 1 else 0
  have hind (f : Cube m → Prop) : energy (ind f) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 3^m)).mpr
    calc
      _ ≤ ∑ _ : Cube m, (1:ℝ) := sum_le_sum fun x _ => by simp [ind]; split <;> norm_num
      _ = _ := by simp [Cube]
  have eq : (fun p => avg p fun x y => if a x ∧ b y then 1 else 0) =
      corr (ind a) (ind b) := by
    ext p
    unfold corr
    congr 1
    funext x y
    by_cases ha : a x <;> by_cases hb : b y <;> simp [ind, ha, hb]
  rw [eq]
  apply (energy_bound (ind a) (ind b) L hδ hL).trans
  exact mul_le_of_le_one_right hδ (by linarith [hind a, hind b])

open scoped Classical in
theorem test_rect (a b : Cube m → Prop) (L : (ℝ → ℝ) →ₗ[ℝ] ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hL : ∀ k : ℕ, |L (fun p => eig p ^ k)| ≤ δ) :
    |L (fun p => avg p (fun x y => if a x ∧ b y then 1 else 0))| ≤ δ :=
  test_rect_le a b L hδ fun k _ => hL k

end Cslib.Communication.Hierarchy.AM.Spectral
