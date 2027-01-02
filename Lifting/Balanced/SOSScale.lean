module

public import Lifting.Balanced.SOSGoal

@[expose] public section

/-! Choose a dyadic correction scale for each prescribed root degree. -/
noncomputable section
namespace SmoothLift
open Real Scales Corrected

lemma η_eq (k : ℕ) : η (k+12) = 64 * exp (-(log 2) * 2^k) := by
  have he : (2:ℕ)^(k+12) / 4096 = 2^k := by
    rw [pow_add,show (2:ℕ)^12 = 4096 by norm_num, Nat.mul_div_cancel _ (by decide)]
  rw [η, he, one_div, inv_pow, neg_mul, exp_neg]
  congr 2
  rw [mul_comm, show (2:ℝ)^k = ((2^k : ℕ) : ℝ) by norm_cast, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]

lemma δ_le (k : ℕ) : δ (k+12+1) ≤ exp (-(log 2) * 2^k) := by
  have h := η_eq k
  unfold η at h
  rw [show (2:ℕ)^(k+12) / 4096 = 2^k by
    rw [pow_add,show (2:ℕ)^12 = 4096 by norm_num, Nat.mul_div_cancel _ (by decide)]] at h
  have he : exp (-(log 2) * 2^k) = (1/2:ℝ)^((2:ℕ)^k) := by linarith
  rw [he, δ]
  have hp : (2:ℕ)^k ≤ 2^(k+12+1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  apply le_trans _ (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hp)
  have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num : (1:ℝ)/8 ≤ 1/2)
     ((2:ℕ)^(k+12+1))
  linarith [show 0 ≤ (1/8:ℝ)^((2:ℕ)^(k+12+1)) by positivity]

lemma cutoff_le {B : ℝ} (hB : 0 < B) (k : ℕ) :
    P (k+12) B (k+12+1) ≤ (2048*B*exp 20) * 2^k := by
  have hu := (P_bounds (k+12) (k+12+1) le_rfl hB.le).2
  rw [(last_lengths _).2, pow_add] at hu
  linarith

set_option maxHeartbeats 500000 in
theorem choose_scale {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ K k : ℝ, 0 < K ∧ 0 < k ∧ ∀ d : ℕ, ∃ m : ℕ, 0 ≤ Scales.P m budget (m+1) ∧
      Balanced.Swap.stageError (Corrected.η m) (Scales.δ (m+1))
        (C * Real.exp (Scales.P m budget (m+1)) * Real.exp (-c*d)) ≤
          (K * Real.exp (-k*d))^2 := by
  have hb : 0 < budget := by unfold budget; positivity
  let D := 2048*budget*exp 20
  have hD : 0 < D := by unfold D; positivity
  have hl : 0 < log 2 := log_pos (by norm_num)
  let α := c / (2 * D)
  have hα : 0 < α := by unfold α; positivity
  have ha : D*α = c / 2 := by unfold α; field_simp
  let q₀ := min (log 2 * α / 2) (c/4)
  have hq : 0 < q₀ := lt_min (by positivity) (by positivity)
  let A := C * exp D
  have hA : 0 < A := by unfold A; positivity
  refine ⟨√(644 + 12*√A + 8*A),q₀/2,by positivity,by positivity,?_⟩
  intro d
  obtain ⟨k,hlo,hhi⟩ := exists_nat_pow_near
    (show (1:ℝ) ≤ 1 + α*d from le_add_of_nonneg_right (by positivity))
    (by norm_num : (1:ℝ) < 2)
  let m := k+12
  refine ⟨m, le_trans ?_ (P_bounds m (m+1) le_rfl hb.le).1, ?_⟩
  · have := kpos m (m+1)
    positivity
  let t := exp (-q₀*d)
  have ht : 0 < t := exp_pos _
  have ht' : t ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) (by positivity))
  have h1 := mul_le_mul_of_nonneg_right (min_le_left (log 2*α/2) (c/4))
    (Nat.cast_nonneg d : (0:ℝ) ≤ _)
  have h2 := mul_le_mul_of_nonneg_right (min_le_right (log 2*α/2) (c/4))
    (Nat.cast_nonneg d : (0:ℝ) ≤ _)
  change q₀*d ≤ _ at h1 h2
  rw [pow_succ] at hhi
  have h0 : exp (-(log 2) * 2^k) ≤ t := by
    apply exp_le_exp.mpr
    linarith only [hl, h1, mul_lt_mul_of_pos_left hhi hl]
  have hη : η m ≤ 64 * t := by
    rw [show m = k+12 by rfl, η_eq]; exact mul_le_mul_of_nonneg_left h0 (by norm_num)
  have hδ := mul_le_mul ((δ_le k).trans h0) (show 1 + η m ≤ 65 by linarith only [ht',hη])
    (by unfold η; positivity) ht.le
  change δ (m+1) * (1 + η m) ≤ t*65 at hδ
  let E := C * exp (P m budget (m+1)) * exp (-c*d)
  have he : E ≤ A*t^2 := by
    have hP : P m budget (m+1) ≤ D * (1+α*d) :=
      (cutoff_le hb k).trans (mul_le_mul_of_nonneg_left hlo hD.le)
    unfold E A t
    rw [mul_assoc, mul_assoc, ← exp_add, sq, ← exp_add, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact exp_le_exp.mpr (by linarith only [hP,h2,congrArg (fun y : ℝ => y*d) ha])
  have he' := he.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one ht.le ht' (by decide : 2 ≠ 0)) hA.le)
  have hs := sqrt_le_sqrt he
  rw [sqrt_mul hA.le, sqrt_sq ht.le] at hs
  have hx : exp (-(q₀ / 2) * d) ^ 2 = t := by
    rw [sq, ← exp_add]; unfold t; congr 1; ring
  rw [mul_pow, hx, sq_sqrt (by positivity)]
  unfold Balanced.Swap.stageError
  linarith only [hη,hδ,he',hs]

end SmoothLift
