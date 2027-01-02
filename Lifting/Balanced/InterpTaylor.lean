module

public import Lifting.Balanced.InterpStrip

@[expose] public section

/-! The Taylor truncation gives a universal real linear combination of
the first d coefficient vectors. Its multipliers are independent of
the underlying probability space, the vector dimension and the point. -/
noncomputable section
open Complex Finset Metric
open scoped Real
namespace Balanced.Interp

def piece (x : ℝ) (f : ℂ → ℂ) (j : ℕ) :=
  (j.factorial : ℂ)⁻¹ * (x : ℂ)^j * iteratedDeriv j f 0

def trunc (x : ℝ) (d : ℕ) (f : ℂ → ℂ) := ∑ j ∈ range d, piece x f j

lemma tail {x r M : ℝ} (hx : 0 < x) (hr : x < r) (hr' : r < 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z : ℂ, ‖f z‖ ≤ M) (d : ℕ) :
    ‖f (x : ℂ) - trunc x d f‖ ≤ M * (x/r)^d * (1-x/r)⁻¹ := by
  have h0 : 0 < r := hx.trans hr
  have hcl : DiffContOnCl ℂ f (ball 0 r) :=
    (hf.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr'))).diffContOnCl
  have hp (j : ℕ) : ‖piece x f j‖ ≤ M * (x / r)^j := by
    have ht := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j h0 hcl (fun z _ => hb z)
    rw [piece, norm_mul, norm_mul, norm_inv, norm_natCast, norm_pow, norm_real, Real.norm_eq_abs,
      abs_of_pos hx]
    apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (j.factorial:ℝ)⁻¹ * x^j)).trans
    rw [div_pow]
    have hne : 0 < (j.factorial : ℝ) := by positivity
    exact le_of_eq (by field_simp)
  have hmem : (x : ℂ) ∈ ball (0:ℂ) 1 := by
    simpa [mem_ball, norm_real, abs_of_pos hx] using hr.trans hr'
  have hs : HasSum (piece x f) (f x) := by
    simpa only [piece, sub_zero, smul_eq_mul, ← mul_assoc] using! hasSum_taylorSeries_on_ball hf hmem
  have htail : HasSum (fun j => piece x f (j+d)) (f x - trunc x d f) := by
    rw [hasSum_nat_add_iff]
    simpa [trunc] using hs
  have hg := hasSum_geometric_of_lt_one (div_pos hx h0).le ((div_lt_one h0).mpr hr)
  refine htail.norm_le_of_bounded (hg.mul_left (M * (x/r)^d)) fun j => ?_
  simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using hp (j+d)

lemma shape_diff (δ : ℝ) : DifferentiableOn ℂ (shape δ) (ball 0 1) :=
  by have := angle_diff δ; unfold shape; fun_prop

lemma shape_smooth (δ : ℝ) (j : ℕ) : ContDiffAt ℂ j (shape δ) 0 :=
  ((shape_diff δ).analyticAt (ball_mem_nhds _ zero_lt_one)).contDiffAt

lemma vanish (δ : ℝ) {j k : ℕ} (h : j < k) :
    iteratedDeriv j (fun z => shape δ z ^ k) 0 = 0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    have e : (fun z => shape δ z ^ (k+1)) = (fun z => shape δ z ^ k) * shape δ :=
      funext fun z => pow_succ _ _
    rw [e, iteratedDeriv_mul ((shape_smooth δ j).pow k) (shape_smooth δ j)]
    apply sum_eq_zero
    intro i hi
    by_cases h' : i < k
    · rw [ih h', mul_zero, zero_mul]
    · have hij : j-i = 0 := by omega
      rw [hij, iteratedDeriv_zero, shape_zero, mul_zero]

def coeff (δ : ℝ) (d k : ℕ) :=
  (trunc (node δ) d (fun z => shape δ z ^ k)).re

lemma coeff_zero {d k : ℕ} (δ : ℝ) (hk : d ≤ k) : coeff δ d k = 0 := by
  unfold coeff trunc
  rw [sum_eq_zero, zero_re]
  intro i hi
  rw [piece, vanish δ ((mem_range.mp hi).trans_le hk), mul_zero]


lemma trunc_linear (N : ℕ) (a : ℕ → ℝ) (δ : ℝ) (d : ℕ) :
    (trunc (node δ) d (fun z => wave N a (angle δ z))).re =
      ∑ k ∈ range N, a k * coeff δ d k := by
  have h (j : ℕ) : piece (node δ) (fun z => wave N a (angle δ z)) j =
      ∑ k ∈ range N, (a k : ℂ) * piece (node δ) (fun z => shape δ z ^ k) j := by
    change (j.factorial : ℂ)⁻¹ * (node δ : ℂ)^j *
      iteratedDeriv j (fun z => ∑ k ∈ range N, (a k : ℂ) * shape δ z ^ k) 0 = _
    rw [iteratedDeriv_fun_sum (f:=fun k z => (a k : ℂ) * shape δ z ^ k)
      (fun k _ => contDiffAt_const.mul ((shape_smooth δ j).pow k)), Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [iteratedDeriv_const_mul_field, mul_left_comm]
    rfl
  unfold trunc coeff
  simp_rw [h]
  rw [sum_comm, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rfl


def ratio (δ : ℝ) := node δ / ((node δ + 1)/2)

lemma ratio_bounds {δ : ℝ} (hδ : 0 < δ) : 0 < ratio δ ∧ ratio δ < 1 := by
  obtain ⟨hx,hx'⟩ := node_bounds hδ
  unfold ratio
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  linarith

lemma scalar {N : ℕ} {a : ℕ → ℝ} {δ A B : ℝ} (hδ : 0 < δ)
    (hA : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |∑ k ∈ range N, a k * t^k| ≤ A)
    (hB : ∑ k ∈ range N, |a k| * Real.exp (4*δ)^k ≤ B) (d : ℕ) :
    |(∑ k ∈ range N, a k) - ∑ k ∈ range N, a k * coeff δ d k| ≤
    √A * √B * ratio δ ^ d * (1-ratio δ)⁻¹ := by
  let f := fun z => wave N a (angle δ z)
  obtain ⟨hx,hx'⟩ := node_bounds hδ
  have hf : DifferentiableOn ℂ f (ball 0 1) := by
    have := angle_diff δ
    unfold f wave
    fun_prop
  have ht := tail hx (r:=(node δ + 1)/2) (by linarith) (by linarith) hf
    (fun z => wave_middle hA hB (angle_im hδ z)) d
  have he : f (node δ) = ↑(∑ k ∈ range N, a k) := by
    change ∑ k ∈ range N, (a k : ℂ) * shape δ (node δ)^k = _
    simp [shape_node hδ]
  have hb := (Complex.abs_re_le_norm _).trans ht
  rw [sub_re, he, ofReal_re, trunc_linear] at hb
  exact hb

end Balanced.Interp

