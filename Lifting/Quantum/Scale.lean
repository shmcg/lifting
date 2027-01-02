import Lifting.Quantum.Joint
noncomputable section
namespace Quantum
open Finset Matrix Balanced Balanced.Swap Balanced.Interp Real
open scoped MatrixOrder BigOperators
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {n d : ℕ} {R : Type} [Fintype R] [DecidableEq R]
  {δ L e : ℝ}
lemma initReg (ν : ℝ) (hl : 0 ≤ L) (he : 0 ≤ e) :
    Reg (n:=n) (fun _ => (1 : Sq R)) (fun _ => (1 : Sq R)) 1 ν L e := by
  let P : ℕ → Frame n R R := fun k _ => if k = 0 then 1 else 0
  have h (w : Obs n) (t) : series P t w = 1 := by
    simp [series,poly,P,smul_ite]
  refine ⟨fun w => ?_,P,⟨?_,?_,?_⟩,?_⟩
  · rw [avg_const,conjTranspose_one,Matrix.one_mul]
  · intro k i j
    exact .depends ∅ (by simp) _ (fun _ _ _ => rfl)
  · intro t _ _ w; rw [h,gr,conjTranspose_one,Matrix.one_mul]
  · intro k _
    have hm : ∑ w : Obs n, wt w = 1 := by
      simpa only [mul_one,Fintype.expect_const] using! uniform (n:=n) (fun _ => 1)
    by_cases hk : k = 0
    · simp only [P,hk,ite_true,gr,conjTranspose_one,Matrix.one_mul,← Finset.sum_smul,hm,
        Nat.cast_zero,mul_zero,sub_zero]
      exact smul_le_smul_of_nonneg_right (one_le_exp_iff.mpr hl) zero_le_one
    · simp only [P,hk,ite_false,gr,conjTranspose_zero,Matrix.zero_mul,smul_zero,sum_const_zero]
      exact ps zero_le_one (by positivity)
  · intro w
    rw [h,sub_self,gr,conjTranspose_zero,Matrix.zero_mul]
    exact ps zero_le_one he
open SmoothLift SmoothLift.Corrected SmoothLift.FinalDegree
attribute [local instance] Quantum.star
theorem banks :
    ∃ K k : ℝ, 0 < K ∧ 0 < k ∧ ∀ (n d : ℕ), ∃ δ L e : ℝ,
      0 < δ ∧ 0 ≤ L ∧ 0 ≤ e ∧ Bank n (16*δ) L e ∧
      8*e + 2*tailCost δ L d ≤ K * exp (-k*d) := by
  let ν := Local.degreeTilt 0 (1/32) star.ρ
  have hν : 0 < ν := by
    have h : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    exact Real.log_pos (lt_add_of_pos_right _ (mul_pos (mul_pos h (sub_pos.mpr star.lt))
      (by norm_num)))
  let δ := ν/16
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨hr,hr'⟩ := ratio_bounds hd
  let C := geom δ ^ 2 * (1-ratio δ)⁻¹ ^ 2
  let c := -2 * log (ratio δ)
  have hC : 0 < C := by
    have := geom_pos hd
    have := sub_pos.mpr hr'
    unfold C; positivity
  have hc : 0 < c := mul_pos_of_neg_of_neg (by norm_num) (log_neg hr hr')
  obtain ⟨K,k,hK,hk,hscale⟩ := choose_scale hC hc
  refine ⟨4*K^2,2*k,by positivity,by positivity,?_⟩
  intro n d
  obtain ⟨m,hL,hE⟩ := hscale d
  let L := Scales.P m budget (m+1)
  let e := 3*η m+2*Scales.δ (m+1)*(1+η m)
  have ha := η_pos m
  have hb := (Scales.delta_bounds (m+1)).1
  refine ⟨δ,L,e,hd,hL,by unfold e; positivity,bank ?_,?_⟩
  · intro R _ _ A hp ht
    have hh : rate (time m m) (time m (m+1)) = 16*δ := by
      simp only [rate,Local.degreeTilt,last_length,sub_zero,δ,ν]
      ring
    rw [← hh]
    exact unitReg (time_pos m m) (time_strict m m) (by linarith [time_hi m])
      ha hb.le (last_cut m n R) A hp ht
  · have hpow : exp (-c*d) = (ratio δ ^ d)^2 := by
      rw [show -c*(d:ℝ) = (2:ℕ)*(d*log (ratio δ)) by unfold c; push_cast; ring,
        exp_natCast_mul,exp_natCast_mul,exp_log hr]
    have hs : exp (-(2*k)*d) = exp (-k*d)^2 := by
      rw [sq,← exp_add]; congr 1; ring
    let X := C * exp L * exp (-c*d)
    have hx : 0 ≤ X := by unfold X; positivity
    have htail : tailCost δ L d = X := by unfold X; rw [hpow]; rfl
    change 2*e + 12*√X + 8*X ≤ (K*exp (-k*d))^2 at hE
    rw [htail,hs]
    linarith only [hE,hx,sqrt_nonneg X]
end Quantum
