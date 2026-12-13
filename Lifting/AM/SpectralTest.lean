/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.SpectralRect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Separating disjoint inputs by interpolation

Subtract the interpolation formula from evaluation at zero. On the powers of
the nonconstant eigenvalue, low orders cancel exactly and higher orders are
exponentially small. On a nonnegative matrix the negative part of the signed
test sees almost only intersecting inputs.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM.Spectral

open Finset

variable {I : Type} [Fintype I] {m d : ℕ} {p a : I → ℝ}

/-- Subtract the extrapolated value at zero from the true value. -/
def discrepancy (p a : I → ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := f 0 - ∑ i, a i * f (p i)
  map_add' f g := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, mul_sum]
    simp only [mul_left_comm c]

private theorem eig_expand (k : ℕ) (x : ℝ) :
    eig x ^ k = ∑ j ∈ range (k+1), x^j *
      ((3/2)^j * (-1/2)^(k-j) * (k.choose j : ℝ)) := by
  rw [show eig x = x * (3/2) + (-1/2) by unfold eig; ring, add_pow]
  exact sum_congr rfl fun j _ => by rw [mul_pow]; ring

theorem discrepancy_low (h : ∀ k : ℕ, k ≤ d → ∑ i, a i * (p i)^k = (0:ℝ)^k)
    {k : ℕ} (hk : k ≤ d) : discrepancy p a (fun x => eig x ^ k) = 0 := by
  change eig 0 ^ k - ∑ i, a i * eig (p i)^k = 0
  rw [sub_eq_zero]
  simp_rw [eig_expand, mul_sum]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro j hj
  rw [← h j (by have := mem_range.mp hj; omega), sum_mul]
  exact sum_congr rfl fun i _ => mul_assoc _ _ _

private theorem eig_small {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 2/3)
    {k : ℕ} (hk : d + 2 ≤ k) : |eig q ^ k| ≤ (1/2)^(d+2) := by
  have hqv : |eig q| ≤ 1/2 := by
    rw [abs_le]
    unfold eig
    constructor <;> linarith
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) hqv _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)

theorem discrepancy_bound (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 2/3 ∧ 100 ≤ p i * (m:ℝ))
    (ha : ∑ i, |a i| ≤ 11/10)
    (h : ∀ k : ℕ, k ≤ d+2 → ∑ i, a i * (p i)^k = (0:ℝ)^k)
    (k : ℕ) : |discrepancy p a (fun x => eig x ^ k)| ≤ 1/2^d := by
  by_cases hle : k ≤ d+2
  · rw [discrepancy_low h hle, abs_zero]
    positivity
  have hk : d + 2 ≤ k := le_of_not_ge hle
  have hh : |∑ i, a i * eig (p i)^k| ≤ 11/10 * (1/2)^(d+2) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i, |a i| * (1/2)^(d+2) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (eig_small (hp i).1 (hp i).2.1 hk) (abs_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right ha (by positivity)
  change |eig 0 ^ k - ∑ i, a i * eig (p i)^k| ≤ _
  apply (abs_sub _ _).trans
  apply (add_le_add (eig_small le_rfl (by norm_num : (0:ℝ) ≤ 2/3) hk) hh).trans
  rw [pow_add, one_div_pow]
  linarith [show (0:ℝ) ≤ 1 / 2^d by positivity]

private theorem small_disjoint {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 2/3)
    (hm : 100 ≤ q * (m:ℝ)) : (1-q)^m ≤ 1/100 := by
  have hq : 0 ≤ 1-q := by linarith
  have hm' : 100 ≤ (1+q)^m := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ q) m)
    linarith
  have hh : (1-q)^m * 100 ≤ 1 := by
    calc
      _ ≤ (1-q)^m * (1+q)^m := mul_le_mul_of_nonneg_left hm' (by positivity)
      _ = ((1-q)*(1+q))^m := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg q])
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 100)).mpr hh

theorem discrepancy_gap (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 2/3 ∧ 100 ≤ p i * (m:ℝ))
    (ha : ∑ i, |a i| ≤ 11/10) (hs : ∑ i, a i = 1)
    (H : Cube m → Cube m → ℝ) (hn : ∀ x y, 0 ≤ H x y)
    (hy : ∀ x y, apart x y → 5/12 ≤ H x y)
    (hf : ∀ x y, ¬ apart x y → H x y ≤ 1/3) :
    1/20 ≤ discrepancy p a (fun t => avg t H) := by
  let B := (1/100) * avg 0 H + 1/3
  have hlo := avg_lower hy
  have hz : 0 ≤ avg 0 H := by linarith
  have hb : 0 ≤ B := by unfold B; positivity
  have hu (i) : avg (p i) H ≤ B := by
    refine (avg_upper hf (hp i).1 (by linarith [(hp i).2.1])).trans ?_
    exact add_le_add_left (mul_le_mul_of_nonneg_right
      (small_disjoint (hp i).1 (hp i).2.1 (hp i).2.2) hz) _
  have hi (i) : a i * avg (p i) H ≤ (a i + |a i|) * (B/2) := by
    have nn : 0 ≤ avg (p i) H := avg_nonneg (hp i).1 (by linarith [(hp i).2.1]) hn
    by_cases hai : 0 ≤ a i
    · rw [abs_of_nonneg hai]
      linarith [mul_le_mul_of_nonneg_left (hu i) hai]
    · rw [abs_of_neg (not_le.mp hai), add_neg_cancel, zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hai) nn
  have hh : (∑ i, a i * avg (p i) H) ≤ (1 + 11/10) * (B/2) := by
    refine (sum_le_sum (s := univ) fun i _ => hi i).trans ?_
    rw [← sum_mul, sum_add_distrib, hs]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  change 1/20 ≤ avg 0 H - ∑ i, a i * avg (p i) H
  unfold B at hh
  linarith

/-- A signed test for nowhere-equal strings from interpolation nodes. -/
def apartSeparator (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 2/3 ∧ 100 ≤ p i * (m:ℝ))
    (ha : ∑ i, |a i| ≤ 11/10)
    (h : ∀ k : ℕ, k ≤ d+2 → ∑ i, a i * (p i)^k = (0:ℝ)^k) :
    Separator (apart (m := m)) d where
  eval := (discrepancy p a).comp
    ({ toFun := fun H t => avg t H
       map_add' := by intro F G; ext t; simp
       map_smul' := by intro c F; ext t; simp } : (Cube m → Cube m → ℝ) →ₗ[ℝ] (ℝ → ℝ))
  rect := fun u v => test_rect u v (discrepancy p a) (by positivity) (discrepancy_bound hp ha h)
  gap := discrepancy_gap hp ha (by simpa using h 0 (by omega))

end Cslib.Communication.Hierarchy.AM.Spectral
