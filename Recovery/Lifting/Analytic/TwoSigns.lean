import Lifting.Analytic.HCTangent

/-! Sharp two-point hypercontractivity at the exponent used for the selector. -/
noncomputable section
namespace BaseLimit
open Real
variable {p x a b : ℝ}

private lemma curvature (hp : p ≤ 2) (hx : -1 < x) (hy : x < 1) :
    2 ≤ (1+x)^(p-1-1) + (1-x)^(p-1-1) := by
  have h : 0 < 1+x := by linarith
  have k : 0 < 1-x := by linarith
  have t : 1 ≤ (1+x)^(p-1-1) * (1-x)^(p-1-1) := by
    rw [← Real.mul_rpow h.le k.le]
    apply Real.one_le_rpow_of_pos_of_le_one_of_nonpos (mul_pos h k) (by nlinarith [sq_nonneg x]) (by linarith)
  have u := Real.rpow_pos_of_pos h (p-1-1)
  have v := Real.rpow_pos_of_pos k (p-1-1)
  nlinarith [sq_nonneg ((1+x)^(p-1-1) - (1-x)^(p-1-1))]

private lemma paired (hp : 1 < p) (hp' : p ≤ 2) (hx : -1 ≤ x) (hy : x ≤ 1) :
    2 + p*(p-1)*x^2 ≤ (1+x)^p + (1-x)^p := by
  let f (t : ℝ) := (1+t)^p + (1-t)^p - p*(p-1)*t^2
  let g (t : ℝ) := p*(1+t)^(p-1) - p*(1-t)^(p-1) - 2*p*(p-1)*t
  have df (t : ℝ) : HasDerivAt f (g t) t := by
    have l := ((hasDerivAt_id' t).const_add (1:ℝ)).rpow_const (p := p) (Or.inr hp.le)
    have r := ((hasDerivAt_id' t).const_sub (1:ℝ)).rpow_const (p := p) (Or.inr hp.le)
    convert (l.add r).sub (((hasDerivAt_id' t).pow 2).const_mul (p*(p-1))) using 1
    simp only [g]; ring
  have mg : MonotoneOn g (Set.Icc (-1) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t =>
      p*(p-1)*((1+t)^(p-1-1)+(1-t)^(p-1-1)-2)) (convex_Icc _ _) ?_ ?_ ?_
    · have h : Continuous (fun t : ℝ => t^(p-1)) :=
        Real.continuous_rpow_const (sub_nonneg.mpr hp.le)
      have l : Continuous (fun t : ℝ => (1+t)^(p-1)) := h.comp (continuous_const.add continuous_id')
      have r : Continuous (fun t : ℝ => (1-t)^(p-1)) := h.comp (continuous_const.sub continuous_id')
      exact (((l.const_mul p).sub (r.const_mul p)).sub (continuous_const.mul continuous_id')).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      have l := ((hasDerivAt_id' t).const_add (1:ℝ)).rpow_const (p := p-1)
        (Or.inl (by dsimp; linarith [ht.1]))
      have r := ((hasDerivAt_id' t).const_sub (1:ℝ)).rpow_const (p := p-1)
        (Or.inl (by dsimp; linarith [ht.2]))
      convert (((l.const_mul p).sub (r.const_mul p)).sub
        ((hasDerivAt_id' t).const_mul (2*p*(p-1)))).hasDerivWithinAt using 1
      ring
    · intro t ht
      rw [interior_Icc] at ht
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (sub_nonneg.mpr (curvature hp' ht.1 ht.2))
  have cv : ConvexOn ℝ (Set.Icc (-1) 1) f := by
    apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (continuous_iff_continuousAt.mpr
      (fun t => (df t).continuousAt)).continuousOn (fun t _ => (df t).differentiableAt.differentiableWithinAt)
    rw [show deriv f = g by funext t; exact (df t).deriv]
    exact mg.mono interior_subset
  have e := cv.2 (show x ∈ Set.Icc (-1:ℝ) 1 from ⟨hx,hy⟩)
    (show -x ∈ Set.Icc (-1:ℝ) 1 from ⟨by linarith,by linarith⟩)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at e
  rw [show (1:ℝ)/2*x + 1/2*(-x) = 0 by ring] at e
  simp only [f,add_zero,sub_zero,Real.one_rpow,← sub_eq_add_neg,sub_neg_eq_add] at e
  linarith


def lp2 (p a b : ℝ) := ((a^p+b^p)/2)^(1/p)

lemma lp2_nn (p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ lp2 p a b :=
  rpow_nonneg (by positivity) _

lemma lp2_pow (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    lp2 p a b ^ p = (a^p+b^p)/2 := by
  rw [lp2,one_div,rpow_inv_rpow (by positivity) hp.ne']

lemma two_sign_bound (hp : 1 < p) (hp' : p ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a+b)/2)^2 + (p-1)*((a-b)/2)^2 ≤ lp2 p a b ^ 2 := by
  have h0 : 0 < p := by linarith
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have e : a = 0 := by linarith
    have f : b = 0 := by linarith
    rw [e,f]
    simpa using sq_nonneg (lp2 p 0 0)
  let x := (a-b)/(a+b)
  let m := (a+b)/2
  have hm : 0 < m := by unfold m; positivity
  have hx : -1 ≤ x := (le_div_iff₀ h).mpr (by linarith)
  have hy : x ≤ 1 := (div_le_iff₀ h).mpr (by linarith)
  have k := paired hp hp' hx hy
  have hp2 : 1 ≤ 2/p := (le_div_iff₀ h0).mpr (by linarith)
  have ux : 0 ≤ 1+x := by linarith
  have uy : 0 ≤ 1-x := by linarith
  have t := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ ((1+x)^p + (1-x)^p)/2 - 1 from by
      linarith [rpow_nonneg ux p, rpow_nonneg uy p]) hp2
  rw [add_sub_cancel] at t
  have g : 1+(p-1)*x^2 ≤ lp2 p (1+x) (1-x)^2 := by
    rw [lp2, ← rpow_mul_natCast (by positivity),show 1/p * ((2:ℕ):ℝ) = 2/p by ring]
    refine le_trans ?_ t
    field_simp
    linarith
  have ha' : a = m * (1+x) := by unfold m x; field_simp; ring
  have hb' : b = m * (1-x) := by unfold m x; field_simp; ring
  have he : lp2 p a b = m * lp2 p (1+x) (1-x) := by
    conv_lhs => rw [ha',hb']
    unfold lp2
    rw [mul_rpow hm.le ux,mul_rpow hm.le uy,← mul_add,
      mul_div_assoc, mul_rpow (rpow_nonneg hm.le _) (by positivity),
      one_div,rpow_rpow_inv hm.le h0.ne']
  rw [he,mul_pow,show (a-b)/2 = m*x by unfold m x; field_simp]
  change m^2 + _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left g (sq_nonneg m)]

end BaseLimit
