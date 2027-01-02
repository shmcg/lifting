import Lifting.Analytic.HCThreshold

noncomputable section
namespace BaseLimit
open Finset Real Arbitrary Arbitrary.Nec Balanced.Positive
open scoped BigOperators Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
  {p q : ℝ} {G : Gadget X Y} {n : ℕ}

/-! Probability-norm estimates. Compare the deficit at a smaller exponent
with the deficit of the first absolute moment on the unit sphere. -/

namespace UnitCost

lemma abs_norm {f : X → ℝ} (p : ℝ) : normp p (fun x => |f x|) = normp p f := by
  simp [normp]

lemma np_pow {f : X → ℝ} (hp : 0 < p) :
    normp p f ^ p = 𝔼 x, |f x| ^ p := by
  simpa only [abs_norm] using norm_rpow (f := fun x => |f x|) (fun x => abs_nonneg _) hp

lemma np_sq (f : X → ℝ) : normp 2 f ^ 2 = 𝔼 x, f x ^ 2 := by
  simpa only [Real.rpow_two,sq_abs] using np_pow (f := f) (p := 2) (by norm_num)

lemma zero_np {f : X → ℝ} (hp : 0 < p) (hz : normp p f = 0) : f = fun _ => 0 := by
  have he := (np_pow (f := f) hp).symm
  rw [hz,Real.zero_rpow hp.ne'] at he
  funext x
  have h := (expect_eq_zero_iff_of_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg (f i)) p)).mp
    he x (mem_univ _)
  by_contra e
  exact (Real.rpow_pos_of_pos (abs_pos.mpr e) p).ne' h

variable [Nonempty X]

lemma np_mean (f : X → ℝ) (hp : 1 ≤ p) (he : normp p f = 1) :
    (𝔼 x, |f x|) ≤ 1 := by
  have ha := expect_le_expect (s := univ) (fun x _ => bernoulli (abs_nonneg (f x)) hp)
  have hp0 := zero_lt_one.trans_le hp
  simp only [expect_add_distrib,← mul_expect,expect_sub_distrib,Fintype.expect_const,
    ← np_pow hp0,he,Real.one_rpow] at ha
  exact le_of_mul_le_mul_left (by linarith only [ha]) hp0

lemma np_order (f : X → ℝ) (hq : 0 < q) (hp : q ≤ p) :
    normp q f ≤ normp p f := by
  have hp0 := hq.trans_le hp
  rcases (np_nn p f).eq_or_lt with h|h
  · rw [zero_np hp0 h.symm]
    simp [normp,hq.ne',hp0.ne']
  let a := (normp p f)⁻¹
  let w := fun x => a * f x
  have ha := inv_pos.mpr h
  have hw : normp p w = 1 := by
    rw [norm_mul ha.le hp0, inv_mul_cancel₀ h.ne']
  have hqt : q/p ≤ 1 := (div_le_one hp0).mpr hp
  have hg (x) : |w x| ^ q ≤ (q/p) * (|w x| ^ p) + (1-q/p) * 1 := by
    have hh := Real.geom_mean_le_arith_mean2_weighted (div_nonneg hq.le hp0.le)
      (sub_nonneg.mpr hqt) (Real.rpow_nonneg (abs_nonneg (w x)) p) zero_le_one
      (by ring)
    rwa [Real.one_rpow,mul_one,← Real.rpow_mul (abs_nonneg _),mul_div_cancel₀ _ hp0.ne'] at hh
  have hb := expect_le_expect (s := univ) (fun x _ => hg x)
  simp only [expect_add_distrib,← mul_expect,Fintype.expect_const,← np_pow hp0,← np_pow hq,
    hw,Real.one_rpow,mul_one,add_sub_cancel] at hb
  apply le_of_mul_le_mul_left _ ha
  rw [← norm_mul ha.le hq, inv_mul_cancel₀ h.ne',← Real.rpow_le_rpow_iff (np_nn _ _) zero_le_one hq,Real.one_rpow]
  exact hb

/-- Uniform slack in hypercontractivity after normalizing the target norm. -/
lemma deficit_norm (f : X → ℝ) (hq : 1 ≤ q) (hp : q < p) (hs : p ≤ 2) (he : normp p f = 1) :
    normp q f ^ 2 ≤ 1 - ((p-q)/(p-1)) * (1 - 𝔼 x, |f x|) := by
  have hq0 := zero_lt_one.trans_le hq
  have hp0 := hq0.trans hp
  have ht := sub_pos.mpr (hq.trans_lt hp)
  let t := (p-q)/(p-1)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hp) ht
  have ht1 : t ≤ 1 := (div_le_one ht).mpr (by linarith)
  have hg (x) : |f x| ^ q ≤ t * |f x| + (1-t) * (|f x| ^ p) := by
    have hh := Real.geom_mean_le_arith_mean2_weighted ht0.le (sub_nonneg.mpr ht1)
      (abs_nonneg (f x)) (Real.rpow_nonneg (abs_nonneg (f x)) p) (by ring)
    rw [← Real.rpow_mul (abs_nonneg _),← Real.rpow_add_of_nonneg (abs_nonneg _) ht0.le
      (mul_nonneg hp0.le (sub_nonneg.mpr ht1))] at hh
    have hq' : t+p*(1-t) = q := by unfold t; field_simp; ring
    rwa [hq'] at hh
  have hb := expect_le_expect (s := univ) (fun x _ => hg x)
  simp only [expect_add_distrib,← mul_expect,← np_pow hp0,← np_pow hq0,he,Real.one_rpow] at hb
  have had := (np_order f hq0 hp.le).trans_eq he
  rw [← Real.rpow_two]
  refine (Real.rpow_le_rpow_of_exponent_ge_of_imp (np_nn _ _) had (hp.le.trans hs)
    (by intros; norm_num at *)).trans ?_
  change _ ≤ 1 - t * _
  linarith only [hb]

end UnitCost
end BaseLimit
