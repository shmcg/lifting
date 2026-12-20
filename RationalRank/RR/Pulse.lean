import RR.Base
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Log

/-!
# A bounded polynomial that separates zero from one

Iterate the quadratic 4x(1-x), always choosing the smaller preimage of
the preceding peak. After k inverse steps the peak is at most 4⁻ᵏ,
while the degree is at most 2^(k+1). Rescaling gives the desired interval.
-/

namespace RR
open Polynomial

private noncomputable def quadratic : ℝ[X] := C 4 * (X * (1 - X))

private theorem quadratic_degree : quadratic.natDegree ≤ 2 := by
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have h := natDegree_sub_le (1 : ℝ[X]) X
  simp only [natDegree_one, natDegree_X] at h ⊢
  omega

private theorem quadratic_eval (t : ℝ) : quadratic.eval t = 4 * t * (1 - t) := by
  simp [quadratic, mul_assoc]

private theorem quadratic_range (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    quadratic.eval t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [quadratic_eval]
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr ht'), by nlinarith [sq_nonneg (2*t - 1)]⟩

private theorem peak (k : ℕ) :
    ∃ (p : ℝ) (r : ℝ[X]), 0 ≤ p ∧ 4^k * p ≤ 1 - p ∧ r.natDegree ≤ 2^(k+1) ∧
      r.eval 0 = 0 ∧ r.eval p = 1 ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 → r.eval x ∈ Set.Icc (0 : ℝ) 1 := by
  induction k with
  | zero =>
    refine ⟨1/2, quadratic, by norm_num, by norm_num, quadratic_degree, ?_, ?_, quadratic_range⟩
    · norm_num [quadratic_eval]
    · norm_num [quadratic_eval]
  | succ k ih =>
    obtain ⟨p, r, hp, hk, hd, hz, hpeak, hr⟩ := ih
    have hp' : 0 ≤ 1 - p := le_trans (by positivity) hk
    let y := (1 - Real.sqrt (1 - p)) / 2
    have hy : 0 ≤ y := by
      have h : Real.sqrt (1 - p) ≤ 1 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      dsimp [y]
      linarith
    have hy' : y ≤ 1/2 := by
      dsimp [y]
      linarith [Real.sqrt_nonneg (1 - p)]
    have hpre : 4 * y * (1 - y) = p := by
      dsimp [y]
      nlinarith [Real.sq_sqrt hp']
    refine ⟨y, r.comp quadratic, hy, ?_, ?_, ?_, ?_, ?_⟩
    · apply le_of_mul_le_mul_right _ (show 0 < 1 - y by linarith)
      calc
        _ = 4^k * (4 * y * (1 - y)) := by ring
        _ = 4^k * p := by rw [hpre]
        _ ≤ 1 - p := hk
        _ ≤ (1 - y) * (1 - y) := by nlinarith [mul_nonneg hy (show 0 ≤ 2 - 3*y by linarith)]
    · rw [natDegree_comp, pow_succ 2 (k+1)]
      exact Nat.mul_le_mul hd quadratic_degree
    · simpa [eval_comp, quadratic_eval] using hz
    · rw [eval_comp, quadratic_eval, hpre, hpeak]
    · intro x hx hx'
      rw [eval_comp]
      exact hr _ (quadratic_range x hx hx').1 (quadratic_range x hx hx').2


private theorem pow_clog_four_le (u : ℕ) (hu : 0 < u) : 4 ^ Nat.clog 4 u ≤ 4 * u := by
  by_cases hu' : u = 1
  · simp [hu']
  have h : 1 < u := by omega
  have hk := Nat.clog_pos (show 1 < 4 by decide) h
  calc
    4 ^ Nat.clog 4 u = 4 ^ ((Nat.clog 4 u).pred + 1) := by congr 1; exact (Nat.succ_pred_eq_of_pos hk).symm
    _ = 4 * 4 ^ (Nat.clog 4 u).pred := by rw [pow_succ, mul_comm]
    _ ≤ 4 * u := Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self 4 h).le

/-- A polynomial of degree at most four times the square root of u,
bounded between zero and one on the entire real interval [0,u]. -/
theorem pulse (u : ℕ) (hu : 0 < u) :
    ∃ (a : ℕ) (q : Polynomial ℝ), a^2 ≤ 16*u ∧ q.natDegree ≤ a ∧ q.eval 0 = 0 ∧
      q.eval 1 = 1 ∧ ∀ t : ℝ, 0 ≤ t → t ≤ u → q.eval t ∈ Set.Icc (0 : ℝ) 1 := by
  let k := Nat.clog 4 u
  obtain ⟨p, r, hp, hk, hd, hz, hpeak, hr⟩ := peak k
  refine ⟨2^(k+1), r.comp (C p * X), ?_, ?_, ?_, ?_, ?_⟩
  · calc
      _ = (2^2)^(k+1) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm (k+1) 2]
      _ = 4^k * 4 := by rw [pow_succ]; rfl
      _ ≤ 16 * u := by
        have h : 4^k ≤ 4 * u := pow_clog_four_le u hu
        omega
  · rw [natDegree_comp]
    have h : (C p * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans_eq natDegree_X
    exact (Nat.mul_le_mul hd h).trans_eq (Nat.mul_one _)
  · simpa [eval_comp] using hz
  · simpa [eval_comp] using hpeak
  · intro t ht ht'
    have hu' : (u : ℝ) ≤ 4^k := by exact_mod_cast Nat.le_pow_clog (show 1 < 4 by decide) u
    have ht4 := ht'.trans hu'
    simp only [eval_comp, eval_mul, eval_C, eval_X]
    apply hr _ (mul_nonneg hp ht)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right ht4 hp).trans (hk.trans (sub_le_self _ hp))

end RR
