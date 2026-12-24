module

public import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Tactic.Ring

/-! # Absorbing the address length in the cubic lower bound -/

public section
namespace Collision

private theorem pow4_le_two_pow {ℓ : ℕ} (h : 16 ≤ ℓ) : ℓ^4 ≤ 2^ℓ := by
  induction ℓ, h using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h₁ := Nat.pow_le_pow_left (show 16*(m+1) ≤ 17*m by omega) 4
    rw [mul_pow, mul_pow] at h₁
    rw [pow_succ 2]
    omega

/-- The extra additive address length does not affect the final exponent. -/
theorem cubic_transfer {A ℓ b : ℕ} (h : 16 + 8*A ≤ ℓ)
    (hl : 2^ℓ < A * (ℓ+b)^3) : 2^ℓ ≤ (8*A)*b^3 := by
  have haux (j : ℕ) (hj : ℓ+b ≤ 2*j) : 2^ℓ < (8*A)*j^3 := by
    refine lt_of_lt_of_le hl ?_
    exact (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hj 3)).trans (by ring_nf; exact le_rfl)
  by_cases h' : b ≤ ℓ
  · have hu := haux ℓ (by omega)
    have ht := Nat.mul_le_mul_right (ℓ^3) (show 8*A ≤ ℓ by omega)
    rw [Nat.mul_comm ℓ, ← pow_succ] at ht
    exact (not_lt.mpr (ht.trans (pow4_le_two_pow (by omega))) hu).elim
  · exact (haux b (by omega)).le

/-- An elementary dyadic witness that the polynomial bound fails above
any prescribed threshold. -/
theorem larger_than_polynomial (C d m : ℕ) :
    ∃ ℓ ≥ m, C * (ℓ+1)^d < 2^ℓ := by
  let n := 16 + m + C + d
  have hn : 16 ≤ n := by unfold n; omega
  have hC : C ≤ n := by unfold n; omega
  have hm : m ≤ n := by unfold n; omega
  have hd : d ≤ n := by unfold n; omega
  have hn' : n < 2^n := Nat.lt_two_pow_self
  have hn2 : n ≤ n^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hu : C + (n+1)*d < 2^n := by
    have hmul := Nat.mul_le_mul (show n+1 ≤ 2*n by omega) hd
    rw [Nat.mul_assoc, ← pow_two] at hmul
    have hhigh := Nat.mul_le_mul_right (n^2) (show 4 ≤ n^2 by omega)
    rw [← pow_add] at hhigh
    change 4 * n^2 ≤ n^4 at hhigh
    have hfinal := pow4_le_two_pow hn
    omega
  refine ⟨2^n, hm.trans hn'.le, ?_⟩
  calc
    C * (2^n + 1)^d ≤ 2^C * (2^(n+1))^d := by
      refine Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left ?_ d)
      rw [Nat.pow_succ]
      omega
    _ = 2^(C+(n+1)*d) := by rw [pow_add 2 C, pow_mul]
    _ < 2^(2^n) := Nat.pow_lt_pow_right (by decide) hu

end Collision
