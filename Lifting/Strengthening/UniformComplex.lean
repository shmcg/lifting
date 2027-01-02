import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A chord estimate for a real polynomial on [-1,1].
We clear the negative powers in P((w+w⁻¹)/2), obtaining a reciprocal holomorphic
polynomial. Cauchy's estimate on discs of radius 1/(4d) gives a Lipschitz
constant of order d in the circle coordinate. -/
noncomputable section
namespace Arbitrary.Uniform
open Finset Metric
variable {d : ℕ}

private lemma growth {x : ℝ} (hx : 1 ≤ x) (ha : x ≤ 1 + 1/(4*d:ℝ)) :
    x^(2*d) ≤ 2 := by
  by_cases hd : d = 0
  · simp [hd]
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  let a : ℝ := 1/(4*d:ℝ)
  have ha0 : 0 ≤ a := by unfold a; positivity
  have ha1 : a ≤ 1/4 := by unfold a; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hm : (1/2 : ℝ) ≤ (1-a)^(2*d) := by
    have ht := one_add_mul_le_pow (a := -a) (by linarith) (2*d)
    rw [← sub_eq_add_neg] at ht
    refine le_trans ?_ ht
    unfold a
    push_cast
    field_simp
    linarith
  have hx' : x ≤ 1+a := ha
  have hh : x*(1-a) ≤ 1 := by nlinarith [sq_nonneg a]
  have hb : (x*(1-a))^(2*d) ≤ 1 := pow_le_one₀ (by nlinarith) hh
  rw [mul_pow] at hb
  nlinarith only [hb, mul_le_mul_of_nonneg_left hm (pow_nonneg (by linarith : 0 ≤ x) (2*d))]

private lemma reciprocal_lip (hd : 0 < d) (F : ℂ → ℂ) (hf : Differentiable ℂ F)
    (hr : ∀ z : ℂ, z ≠ 0 → F z = z^(2*d)*F z⁻¹)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖F z‖ ≤ 2) (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖F z - F w‖ ≤ (16*d:ℝ) * ‖z-w‖ := by
  have hin (a : ℂ) (ha : ‖a‖ ≤ 1) : ‖F a‖ ≤ 2 := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := (0:ℂ)) (r := 1)) hf.diffContOnCl
    · rw [frontier_ball 0 one_ne_zero]
      simpa [Metric.mem_sphere] using hb
    · rwa [closure_ball 0 one_ne_zero, Metric.mem_closedBall, dist_zero_right]
  have hbd (a : ℂ) (ha : ‖a‖ ≤ 1 + 1/(4*d:ℝ)) : ‖F a‖ ≤ 4 := by
    rcases le_or_gt ‖a‖ 1 with h|h
    · linarith [hin a h]
    have hne : a ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [hr a hne, norm_mul, norm_pow]
    exact (mul_le_mul (growth h.le ha) (hin a⁻¹ (by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le)) (norm_nonneg _) (by norm_num)).trans
        (by norm_num)
  apply (convex_closedBall (0:ℂ) (1:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hf x) _ (by simp [Metric.mem_closedBall,hw]) (by simp [Metric.mem_closedBall,hz])
  intro a ha
  rw [Metric.mem_closedBall, dist_zero_right] at ha
  have ht : 0 < 1/(4*d:ℝ) := by positivity
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := a) (C := 4) ht
    hf.diffContOnCl ?_).trans ?_
  · intro v hv
    rw [mem_sphere, dist_eq_norm] at hv
    apply hbd
    linarith [norm_le_norm_sub_add v a]
  · rw [div_div_eq_mul_div, div_one]; exact le_of_eq (by ring)

private lemma power_lip (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (d : ℕ) :
    ‖z^d - w^d‖ ≤ d * ‖z-w‖ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_succ, show z^d*z-w^d*w = (z^d-w^d)*z+w^d*(z-w) from by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, hz, hw, one_pow, Nat.cast_succ]
    linarith

private lemma reciprocal_term (z : ℂ) (hz : z ≠ 0) (k : ℕ) (hk : k ≤ d) :
    ((z^2+1)/2)^k * z^(d-k) =
      z^(2*d)*(((z⁻¹^2+1)/2)^k * z⁻¹^(d-k)) := by
  have h : ((z⁻¹^2+1)/2) = ((z^2+1)/2) / z^2 := by field_simp; ring
  rw [h, div_pow _ (z^2) k, inv_pow, ← pow_mul, show 2*d = 2*k + (d-k) + (d-k) from by omega,
    pow_add, pow_add]
  field_simp

/-- Lipschitz estimate in the unit-circle parameter. -/
theorem chord {ι : Type} [Fintype ι] (c : ι → ℝ) (k : ι → ℕ)
    (hk : ∀ i, k i ≤ d) (P : ℝ → ℝ)
    (hP : ∀ t, P t = ∑ i, c i * t^(k i)) (hb : ∀ t, |t| ≤ 1 → |P t| ≤ 2)
    (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    |P z.re - P w.re| ≤ 18 * d * ‖z-w‖ := by
  by_cases hd : d = 0
  · have hh (i : ι) : k i = 0 := Nat.eq_zero_of_le_zero (hd ▸ hk i)
    simp [hP,hh,hd]
  let F (v : ℂ) := ∑ i, (c i : ℂ) * (((v^2+1)/2)^(k i)*v^(d-k i))
  have hF : Differentiable ℂ F := by
    unfold F
    fun_prop
  have hrec (v : ℂ) (hv : v ≠ 0) : F v = v^(2*d)*F v⁻¹ := by
    unfold F
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [reciprocal_term v hv _ (hk i)]
    ring
  have he (v : ℂ) (hv : ‖v‖ = 1) : F v = v^d * (P v.re : ℂ) := by
    have hab : (v^2+1)/2 = v * (v.re:ℂ) := by
      have hh := Complex.sq_norm v
      rw [hv, Complex.normSq_apply] at hh
      rw [div_eq_iff (by norm_num : (2:ℂ) ≠ 0)]
      apply Complex.ext <;> simp [pow_two] <;> nlinarith
    unfold F
    rw [hab, hP]
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_pow, show v^d = v^(k i) * v^(d-k i) by
      rw [← pow_add, Nat.add_sub_of_le (hk i)]]
    ring
  have hb' (v : ℂ) (hv : ‖v‖ = 1) : ‖F v‖ ≤ 2 := by
    rw [he v hv, norm_mul, norm_pow, hv, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hb _ ((Complex.abs_re_le_norm _).trans hv.le)
  have h1 := reciprocal_lip (Nat.pos_of_ne_zero hd) F hF hrec hb' z w hz hw
  have h2 : ‖(w^d-z^d)*(P w.re:ℂ)‖ ≤ (d * ‖z-w‖)*2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev (w^d)]
    exact mul_le_mul (power_lip z w hz hw d) (hb _ ((Complex.abs_re_le_norm _).trans hw.le))
      (abs_nonneg _) (by positivity)
  have hid : z^d * ((P z.re : ℂ) - P w.re) = (F z - F w) + (w^d-z^d)*(P w.re:ℂ) := by
    rw [he z hz, he w hw]
    ring
  have ht := norm_add_le (F z - F w) ((w^d-z^d)*(P w.re:ℂ))
  rw [← hid, norm_mul, norm_pow, hz, one_pow, one_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at ht
  linarith only [h1,h2,ht]

end Arbitrary.Uniform
