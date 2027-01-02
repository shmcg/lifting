import Lifting.Revision.CliqueCurve

/-! Uniform lower half of the PSD-rank curve. The grid parameter is
proportional to 1/√η. The linear lower bound absorbs the polynomial factors
in the recovery error, including when n√η is small. -/
noncomputable section
namespace CliquePSD
open Finset Balanced Balanced.Swap CliqueLP Real
open scoped MatrixOrder BigOperators Classical

variable {n r d m : ℕ} {η C c : ℝ}

private lemma grid_parameters (h₀ : 0 ≤ η) (h₁ : η ≤ 1)
    (hlarge : 200 ≤ (n:ℝ) * √η) :
    ∃ m d : ℕ, 1 ≤ m ∧ 2 ≤ d ∧ 20*m*d+1 ≤ n ∧
      2/(m:ℝ)^2 ≤ η ∧ (n:ℝ)*√η/200 ≤ d := by
  have hp : 0 < √η := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h]
  have hn : (0:ℝ) < n := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h hp.le]
  have hs : √η ≤ 1 := by nlinarith [sq_sqrt h₀]
  let m := ⌈2 / √η⌉₊
  let d := ⌊(n:ℝ)*√η/100⌋₊
  have hm : 2 ≤ (m:ℝ) * √η := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hm' : (m:ℝ) * √η ≤ 3 := by
    have h := (Nat.ceil_lt_add_one (show 0 ≤ 2/√η by positivity)).le
    change (m:ℝ) ≤ _ at h
    have hl := mul_le_mul_of_nonneg_right h hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hl
    linarith
  have hmp : 1 ≤ m := Nat.ceil_pos.mpr (by positivity)
  have hd : (d:ℝ) ≤ (n:ℝ)*√η/100 := Nat.floor_le (by positivity)
  have hd' : (n:ℝ)*√η/100 < (d:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨m,d,hmp,(Nat.le_floor (by linarith : (2:ℝ) ≤ (n:ℝ)*√η/100)),?_,?_,by linarith⟩
  · suffices (20:ℝ)*m*d < n by exact_mod_cast this
    have hmd := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg m)
    linarith [mul_le_mul_of_nonneg_left hm' hn.le]
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < (m:ℝ)^2)).mpr
    have hsq := pow_le_pow_left₀ (by norm_num) hm 2
    rw [mul_pow,sq_sqrt h₀] at hsq
    linarith

lemma near_log (hrec : Arbitrary.SOSRecovery G C c) (hC : 0 < C) (hc : 0 < c)
    (ho : Odd n) (hn : 3 ≤ n) (h₀ : 0 ≤ η) (h₁ : η ≤ 1)
    (hr : NearOrder n η r) (hlarge : 200 ≤ (n:ℝ)*√η) :
    c/200 * ((n:ℝ)*√η) ≤ log C + log r + 4*log n := by
  have hl := near_linear ho hn h₀ hr
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  obtain ⟨m,d,hm,hd,hnd,hη,hd'⟩ := grid_parameters h₀ h₁ hlarge
  have he := near_obstruction hrec ho hd hm hnd hη hr
  have hi : 1/(n:ℝ)^2 ≤ η/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hsq := pow_le_pow_left₀ (by norm_num) hlarge 2
    rw [mul_pow,sq_sqrt h₀] at hsq
    linarith
  have h := log_le_log (by positivity) (hi.trans he)
  rw [log_div (by norm_num) (by positivity),log_one,log_mul (by positivity) (by positivity),
    log_mul hC.ne' (by positivity),log_mul hr'.ne' (by positivity),
    log_exp,log_pow] at h
  push_cast at h
  linarith [mul_le_mul_of_nonneg_left hd' hc.le]

lemma lower_logs (hn : 3 ≤ n) (hl : n ≤ 2*r) :
    log 2 ≤ log (1+(r:ℝ)) ∧ log r ≤ log (1+(r:ℝ)) ∧
    log n ≤ 2*log (1+(r:ℝ)) := by
  have hr : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl' : (n:ℝ) ≤ 2*r := by exact_mod_cast hl
  refine ⟨log_le_log (by norm_num) (by linarith),log_le_log (by linarith) (by linarith),?_⟩
  have h := log_le_log hn' (show (n:ℝ) ≤ (1+r)^2 by nlinarith)
  rw [log_pow] at h
  norm_num at h
  exact h

theorem rankUp_lower : ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, Odd n → 3 ≤ n →
    ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
    b * (log n + n * √η) ≤ log (1+(rankUp n η:ℝ)) := by
  obtain ⟨C,c,hC,hc,hrec⟩ := four_recovery
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let K := (|log C| + c)/log 2 + 9
  have hK : 0 < K := by unfold K; positivity
  refine ⟨(c/200)/(c/100+K),by positivity,?_⟩
  intro n ho hn η h₀ h₁
  let r := rankUp n η
  have hr : NearOrder n η r := (rankUp_min n h₁).1
  obtain ⟨h2',hr',hn'⟩ := lower_logs hn (near_linear ho hn h₀ hr)
  let L := log (1+(r:ℝ))
  have hC' : |log C| + c ≤ (|log C| + c)/log 2 * L := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h2]
    exact mul_le_mul_of_nonneg_left h2' (by positivity)
  have h : c/200 * ((n:ℝ)*√η) ≤ K*L := by
    have hL : 0 < L := h2.trans_le h2'
    dsimp only [K,L] at *
    by_cases hlarge : 200 ≤ (n:ℝ)*√η
    · linarith [near_log hrec hC hc ho hn h₀ h₁ hr hlarge,le_abs_self (log C)]
    · linarith [mul_lt_mul_of_pos_left (lt_of_not_ge hlarge) hc,abs_nonneg (log C)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  change _ ≤ L * _
  dsimp only [L] at *
  linarith [mul_le_mul_of_nonneg_left hn' hc.le]

end CliquePSD
