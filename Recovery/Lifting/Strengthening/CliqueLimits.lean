import Lifting.Strengthening.CliqueSemantic

/-! Consequences for variable additive error. Logarithms are natural. -/
noncomputable section
namespace CliqueLP
open Filter Topology

/-- Uniformly over all errors up to Kn, a common LP needs exponential size. -/
theorem linear_error {K : ℝ} (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (a : ℝ) (m : ℕ), 3 ≤ n → 0 ≤ a →
      a ≤ K*n → CommonLP n a m → Real.exp (c*n) ≤ (m:ℝ)+1 := by
  obtain ⟨b,_,hb,_,H⟩ := commonLP_tradeoff
  refine ⟨b/(1+K), by positivity, ?_⟩
  intro n a m hn ha hu hp
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  obtain ⟨hmin,hl,_⟩ := H n a hn ha
  have hlm : (L n a:ℝ) ≤ m := by exact_mod_cast hmin.2 hp
  have hu' : (n:ℝ)/(1+K) ≤ (n:ℝ)^2/(n+a) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu hn0.le]
  apply le_trans _ (add_le_add_left hlm 1)
  rw [← Real.exp_log (show 0 < (L n a:ℝ)+1 by positivity), Real.exp_le_exp]
  apply le_trans _ hl
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le
    (Real.log_nonneg (by linarith)) hu') hb.le

private lemma ratio (n : ℕ) (hn : 3 ≤ n) (a : ℝ) (ha : 0 ≤ a) :
    (Real.log n + (n:ℝ)^2/(n+a))/n = Real.log n/n + (1+a/n)⁻¹ := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : 0 < (n:ℝ)+a := by positivity
  rw [add_div]
  congr 1
  rw [← div_self hn0.ne', ← add_div, inv_div]
  field_simp

/-- Subexponential size is possible exactly when a(n)/n tends to infinity. -/
theorem subexponential_iff (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    Tendsto (fun n : ℕ => Real.log ((L n (a n):ℝ)+1)/n) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => a n/n) atTop atTop := by
  constructor
  · intro h
    refine tendsto_atTop.2 fun K => ?_
    obtain ⟨c,hc,H⟩ := linear_error (le_max_right K 0)
    filter_upwards [h.eventually (gt_mem_nhds hc),eventually_ge_atTop 3] with n hn hn'
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [le_div_iff₀ hn0]
    by_contra! hl
    have hu := H n (a n) _ hn' (ha n) (hl.le.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0.le)) (min_common n (ha n)).1
    rw [← Real.exp_log (show 0 < (L n (a n):ℝ)+1 by positivity), Real.exp_le_exp] at hu
    exact not_lt.mpr hu ((div_lt_iff₀ hn0).mp hn)
  · intro h
    obtain ⟨_,B,_,_,H⟩ := commonLP_tradeoff
    have hl : Tendsto (fun n : ℕ => Real.log n/(n:ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
    have hi := ((tendsto_const_nhds (x := (1:ℝ))).add_atTop h).inv_tendsto_atTop
    have ht := (hl.add hi).const_mul B
    rw [add_zero,mul_zero] at ht
    refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg
      (Real.log_nonneg (by simp)) (Nat.cast_nonneg _)) ?_ ht
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hU := (H n (a n) hn (ha n)).2.2
    have hu := div_le_div_of_nonneg_right hU (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    rw [mul_div_assoc,ratio n hn (a n) (ha n)] at hu
    exact hu

end CliqueLP
