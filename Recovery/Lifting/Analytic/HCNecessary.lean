import Lifting.Analytic.HCComparison

/-! The strict threshold follows even from the estimate on indicators with a finite prefactor. -/
noncomputable section
namespace BaseLimit
open Finset Real Arbitrary Arbitrary.Nec Balanced.Positive Filter Topology
open scoped Classical BigOperators
variable {γ p C : ℝ} {X Y : Type} [Fintype X] [Fintype Y]

variable {G : Gadget X Y}

lemma pair_mix (s : Bool) (u : X → ℝ) (v : Y → ℝ) (t : ℝ) :
    pair (mix G s t) u v = (1-t)*pair (G.dens s) u v + t*pair (G.dens (!s)) u v := by
  simp only [pair,mix,mul_add,mul_expect,expect_add_distrib,mul_left_comm (u _ * v _) (1-t),
    mul_left_comm (u _ * v _) t]

lemma pair_mean (s : Bool) (u : X → ℝ) (v : Y → ℝ) :
    (𝔼 x : X × Y, u x.1 * v x.2) =
      G.freq s * pair (G.dens s) u v + G.freq (!s) * pair (G.dens (!s)) u v := by
  rw [Balanced.eprod]
  simp only [pair,mul_expect,← expect_add_distrib]
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
  have he : G.edge s x y + G.edge (!s) x y = 1 := by
    cases s <;> cases hh : G.g x y <;> norm_num [Gadget.edge,hh]
  rw [mul_left_comm (G.freq _),mul_left_comm (G.freq _),← mul_add,
    Gadget.dens,Gadget.dens,mul_div_cancel₀ _ (G.freq_pos _).ne',
    mul_div_cancel₀ _ (G.freq_pos _).ne',he,mul_one]

lemma mix_gain {a b N t : ℝ} (ht : 0 < t) (ht' : t < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hN : 0 ≤ N) (h : a^2 ≤ N*((1-t)*a + t*b)) :
    a+t*(a-b) ≤ N := by
  by_cases h0 : a = 0
  · rw [h0]
    nlinarith only [mul_nonneg ht.le hb,hN]
  have hpos := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') (ha.lt_of_ne (Ne.symm h0)))
    (mul_nonneg ht.le hb)
  apply le_of_mul_le_mul_right _ hpos
  linarith only [sq_nonneg (t*(a-b)), h]

variable [Nonempty X] [Nonempty Y]
lemma strict_gain (hi : Indicators G γ p C) (hg : 1 < γ) (hp : 0 < p) (hc : 0 ≤ C)
    (s : Bool) {u : X → ℝ} {v : Y → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    (1+(1-γ⁻¹)) * (pair (G.dens s) u v - (𝔼 x : X × Y, u x.1 * v x.2)) ≤
      normp p u * normp p v - (𝔼 x : X × Y, u x.1 * v x.2) := by
  let a := pair (G.dens s) u v
  let b := pair (G.dens (!s)) u v
  let t := 1-γ⁻¹
  let N := normp p u * normp p v
  have ht : 0 < t := sub_pos.mpr (inv_lt_one_of_one_lt₀ hg)
  have ht' : t < 1 := sub_lt_self _ (inv_pos.mpr (by linarith))
  have hN : 0 ≤ N := mul_nonneg (np_nn _ _) (np_nn _ _)
  have H (r : Bool) : pair (G.dens r) u v + t*(pair (G.dens r) u v - pair (G.dens (!r)) u v) ≤ N := by
    have h := dual_sq hi hg hp hc r hu hv
    rw [pair_mix] at h
    exact mix_gain ht ht' (pair_nn (G.dens_nonneg _) hu hv) (pair_nn (G.dens_nonneg _) hu hv) hN h
  have h₁ : a + t*(a-b) ≤ N := H s
  have h₂ : b + t*(b-a) ≤ N := by simpa [a,b] using H (!s)
  have aN : a ≤ N := by
    rcases le_total b a with h|h
    · linarith only [h₁,mul_nonneg ht.le (sub_nonneg.mpr h)]
    · linarith only [h₂,h,mul_nonneg ht.le (sub_nonneg.mpr h)]
  rw [pair_mean (G := G) s]
  change (1+t)*(a-(G.freq s*a+G.freq (!s)*b)) ≤ N-(G.freq s*a+G.freq (!s)*b)
  rw [show G.freq s = 1 - G.freq (!s) by linarith only [freq_sum G s]]
  have h0 := mul_le_mul_of_nonneg_left h₁ (G.freq_pos (!s)).le
  have h1 := mul_le_mul_of_nonneg_left aN (show 0 ≤ 1 - G.freq (!s) by linarith only [freq_sum G s,G.freq_pos s])
  linarith only [h0,h1]

lemma indicators_gt_one (hi : Indicators G γ p C) (hg : 1 < γ) (hp : 1 ≤ p) (hc : 0 ≤ C) :
    1 < p := by
  rcases hp.eq_or_lt with hp|hp
  · subst p
    obtain ⟨x,y,hgxy⟩ := G.onto true
    let u : X → ℝ := fun z => if z = x then 1 else 0
    let v : Y → ℝ := fun z => if z = y then 1 else 0
    have hu (z : X) : 0 ≤ u z := by unfold u; split <;> norm_num
    have hv (z : Y) : 0 ≤ v z := by unfold v; split <;> norm_num
    have h := strict_gain hi hg zero_lt_one hc true hu hv
    have he : (𝔼 w : X × Y, u w.1 * v w.2) = normp 1 u * normp 1 v := by
      rw [Balanced.eprod]
      simp only [normp, abs_of_nonneg (hu _), abs_of_nonneg (hv _), div_one, Real.rpow_one,
        ← mul_expect,← expect_mul]
    rw [← he,sub_self] at h
    have ht := sub_pos.mpr (inv_lt_one_of_one_lt₀ hg)
    have hp0 := nonpos_of_mul_nonpos_right h (by linarith : 0 < 1+(1-γ⁻¹))
    have hf : G.freq true < 1 := by linarith only [freq_sum G true,G.freq_pos (!true)]
    have hd : 1 < G.dens true x y := by
      rw [Gadget.dens,Gadget.edge,ite_eq_left hgxy]
      exact (one_lt_div (G.freq_pos _)).mpr hf
    rw [Balanced.eprod] at hp0
    unfold pair at hp0
    have ex : (𝔼 x, 𝔼 y, u x * v y * G.dens true x y) - (𝔼 x, 𝔼 y, u x * v y) =
        (G.dens true x y - 1) / (Fintype.card Y:ℝ) / (Fintype.card X:ℝ) := by
      simp only [Fintype.expect_eq_sum_div_card]
      simp [u,v,ite_mul,sub_div,← Finset.sum_div]
    rw [ex] at hp0
    exact False.elim ((div_pos (div_pos (sub_pos.mpr hd) (by positivity)) (by positivity)).not_ge hp0)
  · exact hp

theorem necessary (hi : Indicators G γ p C) (hg : 1 < γ) (hp : 1 ≤ p) (hc : 0 ≤ C) :
    ∃ q, 1 < q ∧ q < p ∧ HC G q := by
  have ht := sub_pos.mpr (inv_lt_one_of_one_lt₀ hg)
  have hp' := indicators_gt_one hi hg hp hc
  obtain ⟨q,hq,hqp,hK⟩ := near_exponent hp' (show 1 < 1+(1-γ⁻¹) by linarith)
    (show 1 ≤ (Fintype.card (X × Y) : ℝ) by exact_mod_cast Fintype.card_pos (α := X × Y))
  refine ⟨q,hq,hqp,?_⟩
  intro s u v hu hv
  have hg' := norm_gap (f := fun x : X × Y => u x.1 * v x.2)
      (fun x => mul_nonneg (hu _) (hv _)) hq hqp.le hK
  rw [norm_prod,norm_prod] at hg'
  have h := (strict_gain hi hg (by linarith) hc s hu hv).trans hg'
  have hs := le_of_mul_le_mul_left h (by linarith : 0 < 1+(1-γ⁻¹))
  unfold pair at hs
  linarith only [hs]

end BaseLimit
