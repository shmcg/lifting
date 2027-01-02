import Lifting.Analytic.HCDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A quantitative comparison of two power deficits on a bounded alphabet. -/
noncomputable section
namespace BaseLimit
open Finset Real Arbitrary Arbitrary.Nec Balanced.Positive Filter Topology
open scoped Classical BigOperators
variable {γ p C : ℝ} {X Y : Type} [Fintype X] [Fintype Y]

variable {q L K : ℝ}

lemma deficit (hp : 1 < q) (hpq : q ≤ p) (hK : 1 ≤ K)
    (h : (p-1)*K^(p-q) ≤ L*(q-1)) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ K) :
    q * (x^p - 1 - p*(x-1)) ≤ L*p * (x^q - 1 - q*(x-1)) := by
  have pq := hp.trans_le hpq
  have pq' : 0 < p := by linarith
  have q' : 0 < q := by linarith
  let f (t : ℝ) := L*p*t^q - q*t^p
  let g (t : ℝ) := L*p*(q*t^(q-1)) - q*(p*t^(p-1))
  have df (t : ℝ) : HasDerivAt f (g t) t :=
    ((Real.hasDerivAt_rpow_const (Or.inr hp.le)).const_mul (L*p)).sub
      ((Real.hasDerivAt_rpow_const (Or.inr pq.le)).const_mul q)
  have mg : MonotoneOn g (Set.Icc 0 K) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t =>
      L*p*(q*((q-1)*t^(q-1-1))) - q*(p*((p-1)*t^(p-1-1)))) (convex_Icc _ _)
      ?_ ?_ ?_
    · have g₁ := Real.continuous_rpow_const (sub_nonneg.mpr hp.le)
      have g₂ := Real.continuous_rpow_const (sub_nonneg.mpr pq.le)
      exact ((continuous_const.mul (continuous_const.mul g₁)).sub
        (continuous_const.mul (continuous_const.mul g₂))).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ≠ 0 := ht.1.ne'
      exact ((((Real.hasDerivAt_rpow_const (x := t) (p := q-1) (Or.inl ht')).const_mul q).const_mul
        (L*p)).sub (((Real.hasDerivAt_rpow_const (x := t) (p := p-1) (Or.inl ht')).const_mul p).const_mul q)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hg : (p-1) * t^(p-q) ≤ L*(q-1) :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2.le (sub_nonneg.mpr hpq))
          (sub_nonneg.mpr pq.le)).trans h
      have he := mul_le_mul_of_nonneg_right hg
        (mul_nonneg (mul_nonneg pq'.le q'.le) (Real.rpow_nonneg ht.1.le (q-1-1)))
      rw [show p-1-1 = p-q+(q-1-1) by ring,Real.rpow_add ht.1]
      linarith only [he]
  have cv : ConvexOn ℝ (Set.Icc 0 K) f := by
    apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (continuous_iff_continuousAt.mpr
      (fun t => (df t).continuousAt)).continuousOn (fun t _ => (df t).differentiableAt.differentiableWithinAt)
    rw [show deriv f = g by funext t; exact (df t).deriv]
    exact mg.mono interior_subset
  have h₁ : (1:ℝ) ∈ Set.Icc 0 K := ⟨zero_le_one,hK⟩
  have hx₁ : x ∈ Set.Icc 0 K := ⟨hx,hx'⟩
  have ht : g 1 * (x-1) ≤ f x - f 1 := by
    rcases lt_trichotomy 1 x with h|h|h
    · have a := cv.le_slope_of_hasDerivAt h₁ hx₁ h (df 1)
      rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at a
      exact a
    · simp [← h]
    · have a := cv.slope_le_of_hasDerivAt hx₁ h₁ h (df 1)
      rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at a
      linarith only [a]
  simp only [g,f,Real.one_rpow] at ht
  linarith only [ht]

lemma near_exponent (hp : 1 < p) (hL : 1 < L) (hK : 1 ≤ K) :
    ∃ q : ℝ, 1 < q ∧ q < p ∧ (p-1)*K^(p-q) ≤ L*(q-1) := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  have ht : ContinuousAt (fun t : ℝ => (p-1)*K^(p-t)) p := by fun_prop
  have hu : ContinuousAt (fun t : ℝ => L*(t-1)) p := by fun_prop
  have h' : (p-1)*K^(p-p) < L*(p-1) := by
    rw [sub_self,Real.rpow_zero,mul_one]
    exact lt_mul_of_one_lt_left (by linarith) hL
  have ev : ∀ᶠ t in 𝓝[<] p, 1 < t ∧ t < p ∧ (p-1)*K^(p-t) < L*(t-1) :=
    ((eventually_gt_nhds hp).filter_mono nhdsWithin_le_nhds).and
      ((show ∀ᶠ t in 𝓝[<] p, t < p from self_mem_nhdsWithin).and ((ht.eventually_lt hu h').filter_mono nhdsWithin_le_nhds))
  obtain ⟨t,a,b,c⟩ := ev.exists
  exact ⟨t,a,b,c.le⟩

end BaseLimit
