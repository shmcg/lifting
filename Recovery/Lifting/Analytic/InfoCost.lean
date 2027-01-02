import Lifting.Analytic.InfoOpt

/-! A one-class entropy estimate. The log-cardinality term is incurred
only once per product power, independently of the number of coordinates. -/
noncomputable section
namespace Pointwise
open Balanced (Word)
open Balanced.Positive Arbitrary Real Finset
open scoped Classical BigOperators
variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ}
variable {γ p r s m d N a b : ℝ}

lemma ind_norm [Nonempty X] (u : X → ℝ) (hu : ∀ x, u x = 0 ∨ u x = 1)
    (hp : 0 < p) (hp' : p ≤ 2) :
    normp p u ≤ √(𝔼 x, u x) := by
  have he (x : X) : |u x| ^ p = u x := by rcases hu x with h|h <;> simp [h,hp.ne']
  simp only [normp, he, sqrt_eq_rpow]
  have h₀ : 0 ≤ 𝔼 x, u x := expect_nonneg fun x _ => by rcases hu x with h|h <;> simp [h]
  rcases h₀.eq_or_lt with h|h
  · simp [← h, (by positivity : 0 < p⁻¹).ne']
  apply rpow_le_rpow_of_exponent_ge h
  · exact expect_le univ_nonempty fun x _ => by rcases hu x with h|h <;> simp [h]
  · exact one_div_le_one_div_of_le hp hp'

private lemma norm_tilt (hr : 0 < r) (hs : 0 < s) (hm : 0 ≤ m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a * r ≤ m) (hb' : b * s ≤ m) (hd : 0 < d) :
    d * (√a * √b) ≤ m * exp ((2 * log d - log r - log s) / 2) := by
  have hr' : 0 < √r := sqrt_pos.mpr hr
  have hs' : 0 < √s := sqrt_pos.mpr hs
  have h : exp ((2 * log d - log r - log s) / 2) = d / (√r * √s) := by
    rw [show (2 * log d - log r - log s) / 2 = log d - (log r / 2 + log s / 2) by ring,
      exp_sub,exp_add,← log_sqrt hr.le,← log_sqrt hs.le,exp_log hr',exp_log hs',exp_log hd]
  rw [h,← mul_div_assoc,le_div_iff₀ (mul_pos hr' hs')]
  have hc := mul_le_mul (sqrt_le_sqrt ha') (sqrt_le_sqrt hb') (by positivity) (sqrt_nonneg _)
  rw [sqrt_mul ha,sqrt_mul hb,mul_self_sqrt hm] at hc
  convert mul_le_mul_of_nonneg_right hc hd.le using 1
  ring

def incline (d r s : ℝ) := 2 * log d - log r - log s

lemma price_bound {f : Word n → ℝ} {C : ℝ} (E : Expansion γ C f) (z : Word n)
    (hg : 1 < γ) (hm : 0 ≤ m) (hN : 0 < N) (hd : 0 ≤ d) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a*r ≤ m) (hb' : b*s ≤ m)
    (hC : C ≤ √a * √b) (hl : d*f z ≤ a*r) (hl' : d*f z ≤ b*s) :
    letI := E.fin
    2 * log γ * (∑ i, (width (E.s i) : ℝ) * (d * E.c i * cube (E.s i) z)) ≤
      d * f z * (incline d r s + 2 * log N) + 2*m/N := by
  let := E.fin
  have hnn (i : E.I) : 0 ≤ d * E.c i * cube (E.s i) z :=
    mul_nonneg (mul_nonneg hd (E.nn i)) (cube_nn _ _)
  have hsum : ∑ i, d * E.c i * cube (E.s i) z = d * f z := by
    rw [E.eq, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rcases (show 0 ≤ d*f z by rw [← hsum]; exact sum_nonneg fun i _ => hnn i).eq_or_lt with h0|h0
  · have hz (i : E.I) : d * E.c i * cube (E.s i) z = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp (hsum.trans h0.symm) i (mem_univ i)
    simp only [hz, ← h0, mul_zero, zero_mul, zero_add, sum_const_zero]
    positivity
  have hrp : 0 < r := hr.lt_of_ne fun h => by rw [← h, mul_zero] at hl; linarith
  have hsp : 0 < s := hs.lt_of_ne fun h => by rw [← h, mul_zero] at hl'; linarith
  have hdp : 0 < d := hd.lt_of_ne fun h => by rw [← h, zero_mul] at h0; linarith
  set L := incline d r s
  have hcost : (∑ i, γ ^ width (E.s i) * (d * E.c i * cube (E.s i) z)) ≤ m * exp (L / 2) := by
    apply le_trans _ (norm_tilt hrp hsp hm ha hb ha' hb' hdp)
    apply le_trans _ (mul_le_mul_of_nonneg_left ((E.price z).trans hC) hd)
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun i _ => by ring)
  have hc : (∑ i, (width (E.s i) * log γ - (L/2 + log N) + 1) *
      (d * E.c i * cube (E.s i) z)) ≤ m / N := by
    have hg' : 0 < γ := by linarith
    refine le_trans ?_ (show (∑ i, γ ^ width (E.s i) * (d * E.c i * cube (E.s i) z)) /
      exp (L/2 + log N) ≤ m/N from ?_)
    · rw [sum_div]
      refine sum_le_sum fun i _ => ?_
      have ht := Real.add_one_le_exp ((width (E.s i) : ℝ)*log γ - (L/2 + log N))
      rw [exp_sub,exp_natCast_mul,exp_log hg'] at ht
      exact (mul_le_mul_of_nonneg_right ht (hnn i)).trans_eq (div_mul_eq_mul_div ..)
    · rw [exp_add, exp_log hN, ← div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ (exp_pos _)).mpr hcost) hN.le
  have ht : 2 * log γ * (∑ i, (width (E.s i) : ℝ) * (d * E.c i * cube (E.s i) z)) =
      d * f z * (L + 2 * log N - 2) +
      2 * (∑ i, (width (E.s i) * log γ - (L/2 + log N) + 1) *
        (d * E.c i * cube (E.s i) z)) := by
    rw [← hsum, sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [ht,mul_div_assoc]
  linarith only [hc,h0]

end Pointwise
