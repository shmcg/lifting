module

public import Mathlib.Data.Nat.Log

@[expose] public section

/-! # Size and depth budgets for the shared block simulation -/

namespace TriangleLift

/-- One root and at most one state per vertex and transcript. Each state runs
a binary tree of depth at most `9759 * k`. -/
theorem block_size {s k : ℕ} (hk : 1 ≤ k) (hs : s ≤ 2^k) :
    (1 + s * 2^(9759*k)) * 2^(9759*k+1) ≤ 2^(19521*k) := by
  have h : s * 2^(9759*k) ≤ 2^(k + 9759*k) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ hs
  have h' : 1 + s * 2^(9759*k) ≤ 2^(k + 9759*k + 1) := by
    rw [Nat.pow_succ]
    have := Nat.one_le_pow (k + 9759*k) 2 (by decide)
    omega
  calc
    _ ≤ 2^(k + 9759*k + 1) * 2^(9759*k+1) := Nat.mul_le_mul_right _ h'
    _ ≤ _ := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Each jump accounts for at least `k` original comparisons. The last
block may be shorter, contributing at most another `k` to the budget. -/
theorem block_depth {k h r : ℕ} (hk : 1 ≤ k) (hkh : k ≤ h) (hr : r ≤ h) :
    (9759*k+1)*(r / k + 1) ≤ 19520*h := by
  calc
    _ ≤ (9760*k)*(r / k + 1) := Nat.mul_le_mul_right _ (by omega)
    _ = 9760 * (k * (r / k) + k) := by rw [Nat.mul_assoc, Nat.mul_succ]
    _ ≤ _ := by
      have := Nat.mul_div_le r k
      omega

/-- Exponential growth in the block width is polynomial in the number of
vertices times the maximum size of a full local comparison tree. -/
theorem block_poly {s b : ℕ} (hs : 0 < s) (n : ℕ) :
    2^(n * max 1 (max (Nat.clog 2 s) b)) ≤ (2*s*2^b)^n := by
  have h : 2^(max 1 (Nat.clog 2 s)) ≤ 2*s := by
    by_cases hs' : 1 < s
    · have hp := Nat.clog_pos (by decide : 1 < 2) hs'
      rw [max_eq_right hp, ← Nat.succ_pred_eq_of_pos hp, Nat.pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self 2 hs').le
    · have hs1 : s = 1 := by omega
      simp [hs1]
  rw [Nat.mul_comm n, Nat.pow_mul]
  apply Nat.pow_le_pow_left
  calc
    _ ≤ 2^(max 1 (Nat.clog 2 s) + b) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h

end TriangleLift
