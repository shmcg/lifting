import Lifting.Revision.RootApprox

/-! The sample count and the cost of lifting each character contribute
only O(log n + t) to the logarithm of the order. -/
noncomputable section
namespace CliquePSD
open Real

lemma root_size {n m r d : ℕ} {t : ℝ} (hn : 3 ≤ n) (ht : 1 ≤ t)
    (hd : (d:ℝ) ≤ 32*t)
    (hm : (m:ℝ) ≤ 100 * (n+1) * ((n:ℝ) + 16^d)^2 / (accuracy n)^2)
    (hr : r ≤ m * 4^(4*d)) :
    log (1 + (r:ℝ)) ≤ 2000 * (log n + t) := by
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : (0:ℝ) < n := by linarith
  have hn' := log_nonneg hn₁
  by_cases hr₀ : r = 0
  · rw [hr₀,Nat.cast_zero,add_zero,log_one]; linarith
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hr₂ : (0:ℝ) < r := by linarith
  have hm₀ : (0:ℝ) < m := by
    exact_mod_cast Nat.pos_of_mul_pos_right ((Nat.pos_of_ne_zero hr₀).trans_le hr)
  have h₀ := log_le_log (by positivity) (show 1+(r:ℝ) ≤ 2*r by linarith)
  rw [log_mul (by norm_num) hr₂.ne'] at h₀
  have h₁ := log_le_log hr₂ (show (r:ℝ) ≤ m * (4:ℝ)^(4*d) by exact_mod_cast hr)
  rw [log_mul hm₀.ne' (by positivity),log_pow] at h₁
  have h₂ := log_le_log hm₀ hm
  unfold accuracy at h₂
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,
    log_div one_ne_zero (by positivity),log_one,log_mul (by norm_num) (by positivity),
    log_pow] at h₂
  have h₃ := log_le_log (by positivity) (show (n:ℝ)+1 ≤ 2*n by linarith)
  rw [log_mul (by norm_num) hn₀.ne'] at h₃
  have h₄ := log_le_log (by positivity) (show (n:ℝ)+16^d ≤ 2*n*16^d by
    nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16) (n:=d)])
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) hn₀.ne', log_pow] at h₄
  push_cast at h₁ h₂
  have h₅ := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)) (Nat.cast_nonneg d)
  have h₆ := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)) (Nat.cast_nonneg d)
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]

end CliquePSD
