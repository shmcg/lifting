module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Scalar interpolation. Work separately at each point of the product
space, and majorize the polynomial on the outer strip by the weighted
sum of its coefficient norms there.
-/
noncomputable section
open Finset Complex Metric
open scoped Real
namespace Balanced.Interp

def wave (N : ℕ) (a : ℕ → ℝ) (z : ℂ) :=
  ∑ k ∈ range N, (a k : ℂ) * (sin z ^ 2)^k

def angle (δ : ℝ) (z : ℂ) : ℂ := -(δ / Real.pi : ℝ) * log (1-z)
def shape (δ : ℝ) (z : ℂ) : ℂ := sin (angle δ z) ^ 2

lemma sin_outer {z : ℂ} {δ : ℝ} (hz : |z.im| ≤ 2*δ) :
    ‖sin z ^ 2‖ ≤ Real.exp (4*δ) := by
  have h : ‖sin z‖ ≤ Real.exp (2*δ) := by
    unfold Complex.sin
    rw [norm_div, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_exp, Complex.norm_exp, mul_I_re, mul_I_re, neg_im, neg_neg, mul_two]
    exact add_le_add (Real.exp_le_exp.mpr (abs_le.mp hz).2)
      (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hz).1]))
  rw [norm_pow, show 4*δ = 2*δ+2*δ by ring, Real.exp_add, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

variable {N : ℕ} {a : ℕ → ℝ} {δ A B : ℝ}

lemma wave_outer (hB : ∑ k ∈ range N, |a k| * Real.exp (4*δ)^k ≤ B)
    {z : ℂ} (hz : |z.im| ≤ 2*δ) : ‖wave N a z‖ ≤ B := by
  refine (norm_sum_le _ _).trans (le_trans ?_ hB)
  refine sum_le_sum fun k _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (sin_outer hz) k)
    (abs_nonneg _)

lemma wave_real (hA : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |∑ k ∈ range N, a k * t^k| ≤ A)
    {z : ℂ} (hz : z.im = 0) : ‖wave N a z‖ ≤ A := by
  have h : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
  conv_lhs => rw [h]
  have he := hA (Real.sin z.re ^ 2) (sq_nonneg _) (Real.sin_sq_le_one _)
  rw [← Real.norm_eq_abs, ← Complex.norm_real] at he
  simpa only [wave, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ofReal_sin]
    using he


open Complex.HadamardThreeLines in
lemma wave_middle (hA : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |∑ k ∈ range N, a k * t^k| ≤ A)
    (hB : ∑ k ∈ range N, |a k| * Real.exp (4*δ)^k ≤ B)
    {z : ℂ} (hz : |z.im| ≤ δ) : ‖wave N a z‖ ≤ √A * √B := by
  let line (w : ℂ) := (z.re : ℂ) + (2 * z.im : ℝ) * I * w
  let f := fun w => wave N a (line w)
  have him (w : ℂ) : (line w).im = 2 * z.im * w.re := by
    simp [line, mul_im, mul_re]
  have hh (w : ℂ) (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) : ‖f w‖ ≤ B := by
    refine wave_outer hB ?_
    rw [him, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_of_le_one_right (by positivity) h1).trans
      (mul_le_mul_of_nonneg_left hz (by norm_num))
  have hf : Differentiable ℂ f := by unfold f wave line; fun_prop
  have hbb : BddAbove ((Norm.norm ∘ f) '' verticalClosedStrip 0 1) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact hh w hw.1 hw.2
  have hreal (w : ℂ) (hw : w ∈ re ⁻¹' {0}) : ‖f w‖ ≤ A :=
    wave_real hA (by rw [him, show w.re = 0 from hw, mul_zero])
  have htop (w : ℂ) (hw : w ∈ re ⁻¹' {1}) : ‖f w‖ ≤ B :=
    hh w (by rw [show w.re = 1 from hw]; norm_num) (le_of_eq hw)
  have he : line (1/2) = z := by
    apply Complex.ext <;> norm_num [line, mul_re, mul_im]
    ring
  have hm := norm_le_interp_of_mem_verticalClosedStrip₀₁' f (z:=1/2)
    (by norm_num [verticalClosedStrip]) hf.diffContOnCl hbb hreal htop
  change ‖wave N a (line (1/2))‖ ≤ _ at hm
  rw [he, show ((1/2 : ℂ)).re = 1 / 2 by norm_num, show (1:ℝ) - 1/2 = 1/2 by norm_num,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hm
  exact hm


lemma angle_im (hδ : 0 < δ) (z : ℂ) : |(angle δ z).im| ≤ δ := by
  rw [angle, neg_mul, neg_im, abs_neg, mul_im, ofReal_im, zero_mul, add_zero, ofReal_re, log_im, abs_mul,
    abs_of_pos (div_pos hδ Real.pi_pos)]
  apply (mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (by positivity : 0 ≤ δ/Real.pi)).trans
  exact le_of_eq (div_mul_cancel₀ _ Real.pi_ne_zero)

lemma angle_diff (δ : ℝ) : DifferentiableOn ℂ (angle δ) (ball 0 1) := by
  intro z hz
  have hz' : 1 - z ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    rw [sub_re, one_re, sub_pos]
    exact (Complex.re_le_norm z).trans_lt (by simpa [mem_ball] using hz)
  apply DifferentiableAt.differentiableWithinAt
  unfold angle
  exact (differentiableAt_const _).mul ((Complex.differentiableAt_log hz').comp z
    ((differentiableAt_const _).sub differentiableAt_id))

def node (δ : ℝ) := 1 - Real.exp (-(Real.pi / 2) / (δ / Real.pi))

lemma node_bounds (hδ : 0 < δ) : 0 < node δ ∧ node δ < 1 := by
  unfold node
  refine ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr ?_), sub_lt_self _ (Real.exp_pos _)⟩
  exact div_neg_of_neg_of_pos (by have := Real.pi_pos; linarith) (by positivity)

lemma shape_zero (δ : ℝ) : shape δ 0 = 0 := by simp [shape,angle]

lemma shape_node (hδ : 0 < δ) : shape δ (node δ) = 1 := by
  have e : angle δ (node δ) = ((Real.pi/2 : ℝ) : ℂ) := by
    unfold angle node
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_sub_cancel, ← Complex.ofReal_log
      (Real.exp_pos _).le, Real.log_exp, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
    congr 1
    field_simp
  rw [shape, e, ← Complex.ofReal_sin, Real.sin_pi_div_two]
  simp

end Balanced.Interp

