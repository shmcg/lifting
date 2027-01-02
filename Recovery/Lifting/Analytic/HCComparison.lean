import Lifting.Analytic.HCTangent
import Lifting.Analytic.HCDual

/-! Uniform near-endpoint comparison. Normalize the product, rather than its factors. -/
noncomputable section
namespace BaseLimit
open Finset Real Arbitrary Arbitrary.Nec Balanced.Positive Filter Topology
open scoped Classical BigOperators
variable {γ p C : ℝ} {X Y : Type} [Fintype X] [Fintype Y]

variable {q L : ℝ}

lemma norm_rpow {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hp : 0 < p) :
    (normp p f)^p = 𝔼 x, f x ^ p := by
  simp only [normp,abs_of_nonneg (hf _)]
  rw [← Real.rpow_mul (expect_nonneg fun x _ => Real.rpow_nonneg (hf x) _),one_div_mul_cancel hp.ne',Real.rpow_one]

lemma norm_mul {f : X → ℝ} {a : ℝ} (ha : 0 ≤ a) (hp : 0 < p) :
    normp p (fun x => a * f x) = a * normp p f := by
  simp only [normp, abs_mul, abs_of_nonneg ha, Real.mul_rpow ha (abs_nonneg _), ← mul_expect]
  rw [Real.mul_rpow (Real.rpow_nonneg ha _) (expect_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul ha,mul_one_div_cancel hp.ne',Real.rpow_one]

lemma norm_prod (u : X → ℝ) (v : Y → ℝ) :
    normp p (fun t : X × Y => u t.1 * v t.2) = normp p u * normp p v := by
  unfold normp
  rw [Balanced.eprod]
  simp only [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),← mul_expect,← expect_mul]
  rw [Real.mul_rpow (expect_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    (expect_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]

lemma bernoulli {x : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) : 1 + p*(x-1) ≤ x^p := by
  simpa only [add_sub_cancel] using one_add_mul_self_le_rpow_one_add
    (s := x-1) (by linarith) hp

variable [Nonempty X] [Nonempty Y]
lemma norm_control {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hq : 1 < q) (hp : q ≤ p)
    (h : (p-1)*(Fintype.card X : ℝ)^(p-q) ≤ L*(q-1))
    (he : (𝔼 x, f x ^ q) = 1) :
    normp p f - (𝔼 x, f x) ≤ L*(1 - (𝔼 x, f x)) := by
  have hq' : 0 < q := by linarith
  have hp' : 0 < p := by linarith
  have hK : 1 ≤ (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos (α := X)
  have hk (x : X) : f x ≤ Fintype.card X := by
    have hx := single_le_sum (f := fun x => f x ^ q)
      (fun x _ => Real.rpow_nonneg (hf x) q) (mem_univ x)
    have hh := he
    rw [Fintype.expect_eq_sum_div_card,div_eq_iff (by positivity),one_mul] at hh
    rw [hh] at hx
    rcases le_total (f x) 1 with h|h
    · exact h.trans hK
    · exact (le_trans (by rw [Real.rpow_one] : f x ≤ (f x)^(1:ℝ))
        ((Real.rpow_le_rpow_of_exponent_le h hq.le).trans hx))
  have hg := expect_le_expect (s := univ)
    (fun x _ => deficit hq hp hK h (hf x) (hk x))
  simp only [← mul_expect,expect_sub_distrib,Fintype.expect_const,he,← norm_rpow hf hp'] at hg
  have hh := bernoulli (np_nn p f) (hq.le.trans hp)
  apply le_of_mul_le_mul_left _ (mul_pos hq' hp')
  linarith only [hg, mul_le_mul_of_nonneg_left hh hq'.le]

lemma norm_gap {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hq : 1 < q) (hp : q ≤ p)
    (h : (p-1)*(Fintype.card X : ℝ)^(p-q) ≤ L*(q-1)) :
    normp p f - (𝔼 x, f x) ≤ L*(normp q f - (𝔼 x, f x)) := by
  have hq' : 0 < q := by linarith
  have hp' : 0 < p := by linarith
  rcases (np_nn q f).eq_or_lt with h0|h0
  · have he := norm_rpow hf hq'
    rw [← h0,Real.zero_rpow hq'.ne'] at he
    have hz : f = fun _ => 0 := by
      funext x
      have ht := (expect_eq_zero_iff_of_nonneg (fun x _ => Real.rpow_nonneg (hf x) q)).mp he.symm x (mem_univ x)
      exact (hf x).eq_or_lt.resolve_right (fun h' => (Real.rpow_pos_of_pos h' q).ne' ht) |>.symm
    rw [hz]
    simp [normp,hq'.ne',hp'.ne']
  let a := (normp q f)⁻¹
  have ha : 0 < a := inv_pos.mpr h0
  have hg (x : X) := mul_nonneg ha.le (hf x)
  have he : (𝔼 x, (a * f x) ^ q) = 1 := by
    rw [← norm_rpow hg hq',norm_mul ha.le hq']
    simp [a, h0.ne']
  have hs := norm_control hg hq hp h he
  rw [norm_mul ha.le hp', ← mul_expect] at hs
  apply le_of_mul_le_mul_left _ ha
  rw [mul_sub,mul_left_comm a L,mul_sub,show a*normp q f = 1 from inv_mul_cancel₀ h0.ne']
  exact hs

end BaseLimit
