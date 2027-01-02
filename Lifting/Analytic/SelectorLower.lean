import Lifting.Analytic.HCComparison
import Lifting.Sparse.Examples

/-! The positive eigenfunction direction for the selector's centered
conditional expectation has eigenvalue 1/√2. Testing HC with equal factors
and differentiating twice at the constant function forces q ≥ 1 + 1/√2. -/
noncomputable section
namespace BaseLimit
open Finset Real Arbitrary Balanced.Positive Filter Topology
open scoped Classical BigOperators

namespace SelectorTest

private lemma curvature {f g : ℝ → ℝ} {b : ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : HasDerivAt g b 0) (h0 : g 0 = 0)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → f 0 ≤ f t) : 0 ≤ b := by
  by_contra! hb
  have ht : {t : ℝ | t⁻¹ * g t < 0} ∈ 𝓝[>] (0:ℝ) := by
    simpa [h0,smul_eq_mul] using! hg.tendsto_slope_zero_right.eventually (gt_mem_nhds hb)
  obtain ⟨t,ht',hw⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset (zero_lt_one : (0:ℝ) < 1)).mp ht
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope f g ht'.1
    (continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)).continuousOn (fun t _ => hf t)
  have hneg : u⁻¹ * g u < 0 := hw hu
  rw [e] at hneg
  exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hu.1.le)
    (div_nonneg (sub_nonneg.mpr (h t ht'.1 ht'.2)) (sub_nonneg.mpr ht'.1.le)))) hneg

private def line (q a t : ℝ) := (1+a*t)^q
private def slope (q a t : ℝ) := a*q*(1+a*t)^(q-1)
private def bend (q w t : ℝ) := (1+w*(t*t))^(q/2)
private def rise (q w t : ℝ) := (w*(t+t))*(q/2)*(1+w*(t*t))^(q/2-1)

private lemma dline {q : ℝ} (hq : 1 ≤ q) (a t : ℝ) :
    HasDerivAt (line q a) (slope q a t) t := by
  simpa only [mul_one,slope] using!
    (((hasDerivAt_id' t).const_mul a).const_add 1).rpow_const (p:=q) (Or.inr hq)

private lemma dslope (q a : ℝ) :
    HasDerivAt (slope q a) (a^2*q*(q-1)) 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).const_mul a).const_add 1).rpow_const (p:=q-1)
    (Or.inl (by norm_num))
  convert h.const_mul (a*q) using 1 <;> first | rfl | (simp only [mul_zero,add_zero,Real.one_rpow]; ring)

private lemma dbend {w : ℝ} (hw : 0 ≤ w) (q t : ℝ) :
    HasDerivAt (bend q w) (rise q w t) t := by
  have d := hasDerivAt_id' t
  have hb : 0 < 1+w*(t*t) := by linarith [mul_nonneg hw (mul_self_nonneg t)]
  simpa only [mul_one,one_mul,rise] using!
    (((d.mul d).const_mul w).const_add 1).rpow_const (p:=q/2) (Or.inl hb.ne')

private lemma drise (q w : ℝ) : HasDerivAt (rise q w) (w*q) 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  have h := (((d.mul d).const_mul w).const_add 1).rpow_const (p:=q/2-1)
    (Or.inl (by norm_num))
  convert ((((d.add d).const_mul w).mul_const (q/2)).mul h) using 1 <;> first | rfl | (simp [Pi.mul_apply]; ring)

private def gap (q w t : ℝ) :=
  line q 1 t + line q (-1) t + line q w t + line q (-w) t - 4*bend q w t

private lemma second {q w : ℝ} (hw : 0 ≤ w) (hq : 1 ≤ q)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ gap q w t) :
    2*w ≤ (1+w^2)*(q-1) := by
  let g (t : ℝ) := slope q 1 t + slope q (-1) t + slope q w t +
    slope q (-w) t - 4*rise q w t
  have hg (t) : HasDerivAt (gap q w) (g t) t :=
    ((((dline hq 1 t).add (dline hq (-1) t)).add (dline hq w t)).add
      (dline hq (-w) t)).sub ((dbend hw q t).const_mul 4)
  have h0 : g 0 = 0 := by simp [g,slope,rise]
  have h' : gap q w 0 = 0 := by norm_num [gap,line,bend]
  have hc := curvature hg (((((dslope q 1).add (dslope q (-1))).add
      (dslope q w)).add (dslope q (-w))).sub ((drise q w).const_mul 4))
      h0 (fun t ht ht' => h'.trans_le (h t ht ht'))
  apply le_of_mul_le_mul_left _ (show 0 < q by linarith)
  linarith only [hc]

def test (w t : ℝ) (x : Bool × Bool) := 1 + (Balanced.sgn x.1 * (if x.2 then w else 1)) * t

private lemma test_nonneg {w t : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (x : Bool × Bool) : 0 ≤ test w t x := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [test,Balanced.sgn] <;> nlinarith

private lemma test_mean (w q t : ℝ) : (𝔼 x, (test w t x)^q) =
    (line q 1 t + line q (-1) t + line q w t + line q (-w) t)/4 := by
  norm_num [test,Balanced.sgn,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,
    Fintype.sum_bool,line]
  ring

set_option maxHeartbeats 1000000 in
private lemma test_edge (w t : ℝ) (hw : w^2 + 2*w = 1) :
    (𝔼 x, 𝔼 y, test w t x * test w t y * Sparse.selector.dens false x y) =
    1 + w*(t*t) := by
  simp only [Gadget.dens,Gadget.freq,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fintype.sum_bool]
  norm_num [test,Balanced.sgn,Sparse.selector,Gadget.edge]
  linear_combination -(t^2/4)*hw

lemma required {q w : ℝ} (h1 : 1 ≤ q) (h : HC Sparse.selector q)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (he : w^2 + 2*w = 1) :
    2*w ≤ (1+w^2)*(q-1) := by
  apply second hw h1
  intro t ht ht'
  have hn := test_nonneg hw hw' ht.le ht'
  have hm := h false _ _ hn hn
  rw [test_edge w t he,← sq (normp q _)] at hm
  have hq : 0 < q := by linarith
  have hh := Real.rpow_le_rpow
    (show 0 ≤ 1 + w*(t*t) by linarith [mul_nonneg hw (mul_self_nonneg t)])
    hm (show 0 ≤ q/2 by positivity)
  rw [← Real.rpow_natCast_mul (np_nn _ _),show (↑(2:ℕ):ℝ)*(q/2) = q by push_cast; ring,
    norm_rpow hn hq,test_mean] at hh
  unfold gap bend
  linarith only [hh]

end SelectorTest

theorem selector_lower {q : ℝ} (h1 : 1 ≤ q) (_h2 : q ≤ 2) (h : HC Sparse.selector q) :
    1 + 1 / Real.sqrt 2 ≤ q := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg (2:ℝ)
  have he := SelectorTest.required h1 h (w:=Real.sqrt 2-1) (by nlinarith)
    (by nlinarith) (by nlinarith)
  rw [← le_sub_iff_add_le' ,div_le_iff₀ (by positivity)]
  have ha : 0 < Real.sqrt 2-1 := by nlinarith
  apply le_of_mul_le_mul_left _ ha
  linarith only [he,congrArg (fun x : ℝ => x * (q-1)) hs]

end BaseLimit
