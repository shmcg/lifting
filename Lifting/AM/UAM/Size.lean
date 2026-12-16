/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Path

@[expose] public section

namespace UAM

/-- Each round records two labels of c bits. Four additional bits record the final flags. -/
theorem out_card (c : ℕ) : Fintype.card (Out c) = 2 ^ ((c+c) * rounds c + 4) := by
  simp only [Out, Flags, Trace, Pair, Lab, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fun, Fintype.card_fin]
  rw [pow_add, pow_mul, pow_add]
  rfl

theorem out_log (c : ℕ) : Real.log (Fintype.card (Out c)) + 1 ≤ 100 * ((c:ℝ)+1)^2 := by
  rw [out_card, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have hlog : Real.log 2 ≤ 1 := by
    exact (Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)).trans (by norm_num)
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)) _) ?_
  unfold rounds
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) c]

theorem final_bound (n c : ℕ)
    (h : (n:ℝ) * (2/3 - 1/50) ≤ (n:ℝ) * (1/3) + (n:ℝ)/20 +
      1000 * (8 * (4 * (rounds c : ℝ) * (10^14 * ((c:ℝ)+1)^3))) +
      40000 * (Real.log (Fintype.card (Out c)) + 1)) :
    n ≤ 10^21 * (c+1)^4 := by
  apply (Nat.cast_le (α := ℝ)).mp
  have h' := h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (out_log c) (by norm_num : (0:ℝ) ≤ 40000)))
  unfold rounds at h'
  push_cast at h' ⊢
  have h24 : ((c:ℝ)+1)^2 ≤ ((c:ℝ)+1)^4 :=
    pow_le_pow_right₀ (by simp) (by decide)
  linarith only [h', h24, sq_nonneg ((c:ℝ)+1)]

theorem fourth_root_bound (n c : ℕ) (h : n ≤ 10^21 * (c+1)^4) :
    (n : ℝ) ^ (1/4 : ℝ) ≤ 10^6 * ((c:ℝ)+1) := by
  rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num)]
  have hh := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at hh
  rw [show (4:ℝ) = (↑(4:ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
  exact hh.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end UAM
