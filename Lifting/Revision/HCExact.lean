import Lifting.Revision.HCActive

noncomputable section
namespace BaseLimit
open Finset Real Arbitrary Arbitrary.Nec Balanced.Positive
open scoped BigOperators Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
  {p q : ℝ} {G : Gadget X Y} {n : ℕ}


namespace UnitCost

/-- Remove the unit-norm hypothesis, including factors with zero norm. -/
lemma rescale {γ : ℝ} (hp : 0 < p)
    (H : ∀ {m : ℕ} (u : (Fin m → X) → ℝ) (v : (Fin m → Y) → ℝ),
      (∀ x, 0 ≤ u x) → (∀ y, 0 ≤ v y) → normp p u = 1 → normp p v = 1 →
      Nonempty (Expansion γ 1 (av G u v))) : Factors G γ p 1 := by
  intro m u v hu hv
  rw [one_mul]
  have hzero : profile G (fun (_ : Fin m → X) (_ : Fin m → Y) => 0) = fun _ => 0 := by
    funext z
    simp [profile]
  rcases (np_nn p u).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_np hp h.symm]
    simpa [hzero] using (const_exp (l := γ) (n := m) (C := 0) le_rfl)
  rcases (np_nn p v).eq_or_lt with k|k
  · rw [← k,mul_zero,zero_np hp k.symm]
    simpa [hzero] using (const_exp (l := γ) (n := m) (C := 0) le_rfl)
  let a := (normp p u)⁻¹
  let b := (normp p v)⁻¹
  have ha : 0 < a := inv_pos.mpr h
  have hb : 0 < b := inv_pos.mpr k
  let U := fun x => a*u x
  let V := fun y => b*v y
  have he : normp p U = 1 := (norm_mul ha.le hp).trans (inv_mul_cancel₀ h.ne')
  have hf : normp p V = 1 := (norm_mul hb.le hp).trans (inv_mul_cancel₀ k.ne')
  have hE := H U V (fun x => mul_nonneg ha.le (hu x)) (fun y => mul_nonneg hb.le (hv y)) he hf
  have hF := mul_exp hE (mul_nonneg h.le k.le)
  have eq : (fun z => (normp p u * normp p v) * av G U V z) =
      profile G (fun x y => u x*v y) := by
    funext z
    unfold av profile
    simp_rw [mul_expect]
    exact expect_congr rfl fun x _ => expect_congr rfl fun y _ => by
      unfold U V a b
      field_simp
  rwa [eq,mul_one] at hF

variable [Nonempty X] [Nonempty Y]

/-- Interpolate the cost above one with a pointwise profile bound below
one. The two deviations are proportional to the same first-moment gap. -/
theorem sharp_of_mixed (hg : Combinatorial G) (hp : threshold G < p) (hp2 : p ≤ 2)
    (hM : ∃ l, 1 < l ∧ Mixed G p l) : ∃ γ, 1 < γ ∧ Factors G γ p 1 := by
  obtain ⟨hq,_,hc⟩ := (threshold_least hg).1
  have hp1 := hq.trans_lt hp
  obtain ⟨γ,C,hγ,hC,_,H⟩ := sufficient hg hc hq hp
  obtain ⟨l,hl,hm⟩ := hM
  obtain ⟨K,hK,hA⟩ := active_cost hg hp1 hp2 hl hm hγ hC H
  let t := (p-threshold G)/(p-1)/2
  have ht : 0 < t := div_pos (div_pos (sub_pos.mpr hp) (sub_pos.mpr hp1)) (by norm_num)
  let s := K/(K+t)
  have hs : 0 < s := div_pos hK (add_pos hK ht)
  have hs' : s < 1 := (div_lt_one (add_pos hK ht)).mpr (lt_add_of_pos_right _ ht)
  refine ⟨(min l γ)^(1-s),Real.one_lt_rpow (lt_min hl hγ) (sub_pos.mpr hs'),
    rescale (zero_lt_one.trans hp1) ?_⟩
  intro m u v hu hv he hf
  let D := gap u + gap v
  have hD : 0 ≤ D := add_nonneg (mean_nonneg_gap hu hp1 he) (mean_nonneg_gap hv hp1 hf)
  have hprof (z) : av G u v z ≤ 1 - t*D := by
    apply (hc_tensor hc (zero_lt_one.trans_le hq) u v hu hv z).trans
    have a := deficit_norm u hq hp hp2 he
    have b := deficit_norm v hq hp hp2 hf
    simp only [abs_of_nonneg (hu _)] at a
    simp only [abs_of_nonneg (hv _)] at b
    unfold t D gap
    linarith only [a,b,sq_nonneg (normp (threshold G) u - normp (threshold G) v)]
  have hB : 0 ≤ 1 - t*D := by
    apply le_trans _ (hprof default)
    exact expect_nonneg fun x _ => expect_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (hu x) (hv y)) (prod_nonneg fun i _ => G.dens_nonneg _ _ _)
  obtain ⟨E⟩ := hA u v hu hv he hf
  refine weaken (split_interp E (zero_lt_one.trans (lt_min hl hγ)).le hs hs' hprof) ?_
  have hcost : 0 ≤ 1 + K*D := by positivity
  refine le_trans (Real.geom_mean_le_arith_mean2_weighted hs.le (sub_nonneg.mpr hs'.le)
    hB hcost (by ring)) (le_of_eq ?_)
  unfold s
  field_simp
  ring

end UnitCost

/-- Sum the exact product expansions for an arbitrary nonnegative factorization. -/
theorem factors_positive {γ : ℝ} (H : Factors G γ p 1) : PositiveRecovery G γ p := by
  intro m ι _ M u v hu hv h
  have he : profile G M = fun z => ∑ i, profile G (fun x y => u i x * v i y) z := by
    funext z
    simp only [profile,h,sum_mul,expect_sum_comm]
  rw [he]
  exact combine _ (fun i => profile G (fun x y => u i x * v i y))
    (fun i => by simpa only [one_mul] using H m (u i) (v i) (hu i) (hv i))

end BaseLimit
