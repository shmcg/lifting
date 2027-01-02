import Lifting.Analytic.HCPowers

/-! A uniform expansion estimate forces a strict one-letter gain over the mean. -/
noncomputable section
namespace BaseLimit
open Finset Real Arbitrary Arbitrary.Nec Balanced.Positive Filter Topology
open scoped Classical BigOperators
variable {γ p C : ℝ} {X Y : Type} [Fintype X] [Fintype Y]

private lemma cube_test {n : ℕ} (b : Bool) (s : Pattern n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t ^ width s * cube s (fun _ => b) ≤ noiseAt b (1-t) (cube s) := by
  unfold noiseAt cube width
  simp_rw [← prod_mul_distrib]
  rw [Balanced.Signed.tensorMean (fun i a => lit (s i) a *
    (if a = b then 2*(1-(1-t)) else 2*(1-t))), ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun i _ => mul_nonneg (pow_nonneg ht _) (lit_nn _ _))
  intro i _
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  cases b <;> cases h : s i with
  | none => norm_num [lit,width1]; linarith
  | some a => cases a <;> norm_num [lit,width1,ht']

private lemma dual_test {n : ℕ} {f : Balanced.Word n → ℝ} (E : Expansion γ C f) (b : Bool)
    (hg : 1 < γ) {t : ℝ} (ht : 0 < t) :
    2 * f (fun _ => b) ≤ t * C + t⁻¹ * noiseAt b (1-γ⁻¹) f := by
  let := E.fin
  have hg0 : 0 < γ := zero_lt_one.trans hg
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (E.price (fun _ => b)) ht.le) (le_refl _))
  have he : noiseAt b (1-γ⁻¹) f = ∑ i, E.c i * noiseAt b (1-γ⁻¹) (cube (E.s i)) := by
    simp only [noiseAt,E.eq,sum_mul,expect_sum_comm,mul_assoc,mul_expect]
  rw [he,E.eq,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hc := E.nn i
  have hn := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cube_test b (E.s i) (inv_nonneg.mpr hg0.le)
      (inv_lt_one_of_one_lt₀ hg).le) hc) (inv_nonneg.mpr ht.le)
  refine le_trans ?_ (add_le_add (le_refl _) hn)
  set k := width (E.s i)
  have hp := mul_pos ht (pow_pos hg0 k)
  have hh : 2 ≤ t*γ^k + t⁻¹*(γ⁻¹)^k := by
    rw [inv_pow,← mul_inv]
    apply le_of_mul_le_mul_right _ hp
    rw [add_mul,inv_mul_cancel₀ hp.ne']
    nlinarith only [sq_nonneg (t * γ^k - 1)]
  have hc' : 0 ≤ cube (E.s i) (fun _ => b) := prod_nonneg fun _ _ => lit_nn _ _
  exact (mul_le_mul_of_nonneg_right hh (mul_nonneg hc hc')).trans (le_of_eq (by ring))

lemma test_powers {G : Gadget X Y}
    (hi : Indicators G γ p C) (hg : 1 < γ) (hp : 0 < p) (hc : 0 ≤ C)
    (s : Bool) {u : X → ℝ} {v : Y → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    2 * pair (G.dens s) u v ^ n ≤
      ((↑n+1 : ℝ)^(Fintype.card X + Fintype.card Y)) *
        (t * C * (normp p u * normp p v)^n) +
      t⁻¹ * pair (mix G s (1 - γ⁻¹)) u v ^ n := by
  let I := Kind X n × Kind Y n
  have hd (i : I) : 2 * part (G.dens s) i ≤
      t * (C * (normp p (hits i.1) * normp p (hits i.2))) +
      t⁻¹ * part (mix G s (1 - γ⁻¹)) i := by
    obtain ⟨E⟩ := hi n (hits i.1) (hits i.2)
      (fun x => by unfold hits; split <;> simp) (fun y => by unfold hits; split <;> simp)
    have a := dual_test E s hg ht
    rw [test_noise] at a
    simpa only [part,test,profile] using a
  have b (i : I) : 2 * (weight u i.1 * weight v i.2 * part (G.dens s) i) ≤
      t * C * (normp p u * normp p v)^n +
      t⁻¹ * (weight u i.1 * weight v i.2 * part (mix G s (1 - γ⁻¹)) i) := by
    have h₁ := mul_le_mul_of_nonneg_left (hd i) (mul_nonneg (weight_nn hu i.1) (weight_nn hv i.2))
    have h₂ := mul_le_mul_of_nonneg_left (weight_norm hu hv hp i) (mul_nonneg ht.le hc)
    linarith only [h₁,h₂]
  have h := sum_le_sum (fun i (_ : i ∈ (univ : Finset I)) => b i)
  rw [← mul_sum, sum_add_distrib, sum_const, ← mul_sum, weight_parts, weight_parts,
    nsmul_eq_mul, card_univ] at h
  simpa only [I,Kind,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one,pow_add] using h

lemma poly_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ)
    (h : ∀ n : ℕ, a^n ≤ (↑n+1 : ℝ)^d * C * b^n) : a ≤ b := by
  by_contra! hba
  have hpos := hb.trans_lt hba
  have h' : Tendsto (fun n : ℕ => ((↑n+1:ℝ)^d * C) * (b/a)^n) atTop (𝓝 0) := by
    have ht := tendsto_pow_const_mul_const_pow_of_lt_one d (div_nonneg hb ha)
      ((div_lt_one hpos).mpr hba)
    refine squeeze_zero_norm' (a := fun n : ℕ => (2^d * |C|) * ((n:ℝ)^d * (b/a)^n)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ ((n:ℝ)+1)^d by positivity),
        abs_of_nonneg (pow_nonneg (div_nonneg hb ha) _)]
      have hcmp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1)
        (show (n:ℝ)+1 ≤ 2*n by linarith) d) (mul_nonneg (abs_nonneg C) (pow_nonneg (div_nonneg hb ha) n))
      rw [mul_pow] at hcmp
      linarith only [hcmp]
    · simpa using ht.const_mul (2^d * |C|)
  obtain ⟨n,hn⟩ := (h'.eventually (gt_mem_nhds zero_lt_one)).exists
  rw [div_pow,← mul_div_assoc,div_lt_one (pow_pos hpos _)] at hn
  exact (h n).not_gt hn

lemma dual_sq {G : Gadget X Y}
    (hi : Indicators G γ p C) (hg : 1 < γ) (hp : 0 < p) (hc : 0 ≤ C)
    (s : Bool) {u : X → ℝ} {v : Y → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    pair (G.dens s) u v ^ 2 ≤
      normp p u * normp p v * pair (mix G s (1 - γ⁻¹)) u v := by
  let a := pair (G.dens s) u v
  let b := pair (mix G s (1 - γ⁻¹)) u v
  have ha : 0 ≤ a := pair_nn (G.dens_nonneg _) hu hv
  have gh : 0 < γ⁻¹ := inv_pos.mpr (by linarith)
  have g1 : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hg
  have ha' : γ⁻¹ * a ≤ b := by
    unfold a b pair
    simp_rw [mul_expect]
    refine expect_le_expect fun x _ => expect_le_expect fun y _ => ?_
    unfold mix
    rw [sub_sub_cancel]
    nlinarith only [mul_nonneg (mul_nonneg (hu x) (hv y))
      (mul_nonneg (sub_nonneg.mpr g1.le) (G.dens_nonneg (!s) x y))]
  have hb : 0 ≤ b := (mul_nonneg gh.le ha).trans ha'
  have hN : 0 ≤ normp p u * normp p v := mul_nonneg (np_nn _ _) (np_nn _ _)
  change a ^ 2 ≤ normp p u * normp p v * b
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hN hb
  have hb' : 0 < b := (mul_pos gh h).trans_le ha'
  apply poly_bound (C := C) (sq_nonneg a) (mul_nonneg hN hb) (Fintype.card X + Fintype.card Y)
  intro n
  have aa : 0 < a^n := pow_pos h _
  have bb : 0 < b^n := pow_pos hb' _
  have htest := test_powers hi hg hp hc s hu hv n (div_pos bb aa)
  change 2 * a^n ≤ _ + (b^n / a^n)⁻¹ * b^n at htest
  rw [inv_div,div_mul_cancel₀ _ bb.ne'] at htest
  rw [sq,mul_pow,mul_pow]
  field_simp at htest
  linarith only [htest]

end BaseLimit
