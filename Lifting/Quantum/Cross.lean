import Lifting.Balanced.InterpPoint
/-! Two-parameter three-lines argument. Only one factor need ever
be controlled off the real axis on each boundary. -/
noncomputable section
namespace Quantum.Cross
open Finset Complex Metric Balanced.Interp
open scoped Real
set_option maxHeartbeats 1400000
variable {N d : ℕ} {δ B : ℝ} {a : ℕ → ℕ → ℝ}

def bi (N : ℕ) (a : ℕ → ℕ → ℝ) (x y : ℂ) :=
  ∑ i ∈ range N, ∑ j ∈ range N, (a i j : ℂ) * (sin x ^ 2)^i * (sin y ^ 2)^j

def Side (N : ℕ) (a : ℕ → ℕ → ℝ) (δ B : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
  ∑ i ∈ range N, |∑ j ∈ range N, a i j * t^j| * Real.exp (4*δ)^i ≤ B

lemma edge (h : Side N a δ B) {x y : ℂ} (hx : |x.im| ≤ 2*δ) (hy : y.im = 0) :
    ‖bi N a x y‖ ≤ B := by
  let t := Real.sin y.re ^ 2
  have he : (t : ℂ) = sin y ^ 2 := by
    unfold t; rw [ofReal_pow,ofReal_sin,show (y.re:ℂ) = y by apply Complex.ext <;> simp [hy]]
  have eq : bi N a x y = wave N (fun i => ∑ j ∈ range N, a i j * t^j) x := by
    simp only [bi,wave,ofReal_sum,ofReal_mul,ofReal_pow,he,sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq]
  exact wave_outer (h t (sq_nonneg _) (Real.sin_sq_le_one _)) hx

lemma swap (x y : ℂ) :
    bi N a x y = bi N (fun i j => a j i) y x := by
  unfold bi; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

open Complex.HadamardThreeLines in
lemma middle (h : Side N a δ B) (g : Side N (fun i j => a j i) δ B)
    (hb : 0 ≤ B) {z : ℂ} (hz : |z.im| ≤ δ) : ‖bi N a z z‖ ≤ B := by
  let line (w : ℂ) := (z.re : ℂ) + (2 * z.im : ℝ) * Complex.I * w
  let f := fun w => bi N a (line w) (line (1-w))
  have him (w : ℂ) : (line w).im = 2 * z.im * w.re := by
    simp [line, mul_im, mul_re]
  have hh (w : ℂ) (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) : |(line w).im| ≤ 2*δ := by
    rw [him, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_of_le_one_right (by positivity) h1).trans
      (mul_le_mul_of_nonneg_left hz (by norm_num))
  have hf : Differentiable ℂ f := by unfold f bi line; fun_prop
  have hbb : BddAbove ((Norm.norm ∘ f) '' verticalClosedStrip 0 1) := by
    refine ⟨∑ i ∈ range N, ∑ j ∈ range N, |a i j| * Real.exp (4*δ)^i * Real.exp (4*δ)^j, ?_⟩
    rintro _ ⟨w,hw,rfl⟩
    have h0 : 0 ≤ w.re := hw.1
    have h1 : w.re ≤ 1 := hw.2
    have h2 := sin_outer (hh w h0 h1)
    have h3 := sin_outer (hh (1-w) (by simp; linarith) (by simp [h0]))
    change ‖bi N a _ _‖ ≤ _
    unfold bi
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (sum_le_sum fun j _ => ?_))
    rw [norm_mul,norm_mul,norm_real,Real.norm_eq_abs,norm_pow _ i,norm_pow _ j]
    gcongr
  have hreal (w : ℂ) (hw : w ∈ re ⁻¹' {0}) : ‖f w‖ ≤ B := by
    have hw' : w.re = 0 := hw
    unfold f
    rw [swap]
    exact edge g (hh _ (by simp [hw']) (by simp [hw'])) (by rw [him,hw',mul_zero])
  have htop (w : ℂ) (hw : w ∈ re ⁻¹' {1}) : ‖f w‖ ≤ B := by
    have hw' : w.re = 1 := hw
    exact edge h (hh _ (by simp [hw']) hw'.le) (by simp [him,hw'])
  have he : line (1/2) = z := by
    apply Complex.ext <;> norm_num [line,mul_re,mul_im]
    ring
  have hm := norm_le_interp_of_mem_verticalClosedStrip₀₁' f (z:=1/2)
    (by norm_num [verticalClosedStrip]) hf.diffContOnCl hbb hreal htop
  unfold f at hm
  rw [show (1:ℂ)-1/2=1/2 by ring, he,show ((1/2 : ℂ)).re = 1 / 2 by norm_num,
    show (1:ℝ) - 1/2 = 1/2 by norm_num,← Real.sqrt_eq_rpow,
    Real.mul_self_sqrt hb] at hm
  exact hm

lemma scalar (hδ : 0 < δ) (h : Side N a δ B) (g : Side N (fun i j => a j i) δ B)
    (hb : 0 ≤ B) (d : ℕ) :
    |(∑ i ∈ range N, ∑ j ∈ range N, a i j) -
      ∑ i ∈ range N, ∑ j ∈ range N, a i j * coeff δ d (i+j)| ≤
      B * ratio δ ^ d * (1-ratio δ)⁻¹ := by
  let f := fun z => bi N a (angle δ z) (angle δ z)
  obtain ⟨hx,hx'⟩ := node_bounds hδ
  have hf : DifferentiableOn ℂ f (ball 0 1) := by
    have := angle_diff δ
    unfold f bi; fun_prop
  have ht := tail hx (r:=(node δ + 1)/2) (by linarith) (by linarith) hf
    (fun z => middle h g hb (angle_im hδ z)) d
  have he : f (node δ) = ↑(∑ i ∈ range N, ∑ j ∈ range N, a i j) := by
    change ∑ i ∈ range N, ∑ j ∈ range N, (a i j:ℂ) * shape δ (node δ)^i * shape δ (node δ)^j = _
    simp [shape_node hδ]
  have hp (k : ℕ) : piece (node δ) f k =
      ∑ i ∈ range N, ∑ j ∈ range N, (a i j : ℂ) * piece (node δ) (fun z => shape δ z ^ (i+j)) k := by
    have hsm (i j) : ContDiffAt ℂ k (fun z => (a i j : ℂ)*shape δ z^(i+j)) 0 :=
      contDiffAt_const.mul ((shape_smooth δ k).pow _)
    have eq : f = fun z => ∑ i ∈ range N, ∑ j ∈ range N, (a i j : ℂ) * shape δ z ^ (i+j) := by
      funext z; simp [f,bi,shape,pow_add,mul_assoc]
    rw [eq,piece,iteratedDeriv_fun_sum (fun i _ => ContDiffAt.sum (fun j _ => hsm i j)),Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [iteratedDeriv_fun_sum (fun j _ => hsm i j),Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [iteratedDeriv_const_mul_field,mul_left_comm]; rfl
  have hl : (trunc (node δ) d f).re =
      ∑ i ∈ range N, ∑ j ∈ range N, a i j * coeff δ d (i+j) := by
    unfold trunc coeff
    simp_rw [hp]
    rw [sum_comm,Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm,Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    rfl
  have hh := (Complex.abs_re_le_norm _).trans ht
  rw [sub_re,he,ofReal_re,hl] at hh
  exact hh
end Quantum.Cross
