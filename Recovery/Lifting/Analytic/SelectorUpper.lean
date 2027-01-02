import Lifting.Analytic.TwoSigns
import Lifting.Sparse.Examples

/-! The common hypercontractive exponent of the four-bit selector.
In each alphabet write (a,i) in the two signs a and a(-1)^i. Only
the constant and singleton coefficients contribute to the bilinear form. -/
noncomputable section
namespace BaseLimit
open Arbitrary.Sparse (selector)
open Finset Real Balanced.Positive
open scoped BigOperators Classical

private lemma combine {m r u v s t k : ℝ}
    (hk : 0 ≤ k) (hk' : k ≤ 1) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : m^2 + k * u^2 ≤ s^2) (j : r^2 + k * v^2 ≤ t^2) :
    ((m+r)/2)^2 + k*(((m-r)/2)^2 + ((u+v)/2)^2) ≤
      ((s+t)/2)^2 + k*((s-t)/2)^2 := by
  have hh := mul_le_mul h j (by positivity) (sq_nonneg _)
  have c : m*r+k*u*v ≤ s*t := by
    apply le_of_sq_le_sq _ (mul_nonneg hs ht)
    nlinarith only [hh,mul_nonneg hk (sq_nonneg (m*v-r*u))]
  have e : ((m+r)/2)^2 + k*((u+v)/2)^2 ≤ ((s+t)/2)^2 := by linarith
  linarith only [mul_le_mul_of_nonneg_left h hk,mul_le_mul_of_nonneg_left j hk,
    mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hk'),mul_nonneg (sq_nonneg k) (sq_nonneg (u-v))]

private lemma four {a b c d p : ℝ} (hp : 1 < p) (hp' : p ≤ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ((a+b+c+d)/4)^2 + (p-1)*(((a+b-c-d)/4)^2 + ((a-b+c-d)/4)^2) ≤
      (((a^p+b^p+c^p+d^p)/4)^(1/p))^2 := by
  have h := combine (sub_nonneg.mpr hp.le) (by linarith)
    (lp2_nn p ha hb) (lp2_nn p hc hd)
    (two_sign_bound hp hp' ha hb) (two_sign_bound hp hp' hc hd)
  have g := h.trans (two_sign_bound hp hp' (lp2_nn p ha hb) (lp2_nn p hc hd))
  have h0 : 0 < p := by linarith
  rw [lp2,lp2_pow h0 ha hb,lp2_pow h0 hc hd] at g
  convert g using 1 <;> ring_nf

abbrev Letter := Bool × Bool
private def av (u : Letter → ℝ) :=
  (u (false,false) + u (false,true) + u (true,true) + u (true,false))/4
private def left (u : Letter → ℝ) :=
  (u (false,false) + u (false,true) - u (true,true) - u (true,false))/4
private def right (u : Letter → ℝ) :=
  (u (false,false) - u (false,true) + u (true,true) - u (true,false))/4

private lemma energy {p : ℝ} (hp : 1 < p) (hp' : p ≤ 2) {u : Letter → ℝ} (hu : ∀ x, 0 ≤ u x) :
    av u ^ 2 + (p-1)*(left u ^ 2 + right u ^ 2) ≤ normp p u ^ 2 := by
  apply le_trans (four hp hp' (hu (false,false)) (hu (false,true))
    (hu (true,true)) (hu (true,false)))
  apply le_of_eq
  simp only [normp,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,
    Fintype.sum_bool,Fintype.card_prod,Fintype.card_bool,abs_of_nonneg (hu _)]
  push_cast
  ring_nf

private lemma pair_sel (s : Bool) (u v : Letter → ℝ) :
    (𝔼 x, 𝔼 y, u x * v y * selector.dens s x y) =
      av u * av v + Balanced.sgn s *
        (left u * (left v + right v) + right u * (left v - right v))/2 := by
  simp only [Arbitrary.Gadget.dens,Arbitrary.Gadget.freq,Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.sum_bool]
  cases s <;>
    norm_num [selector,Arbitrary.Gadget.edge,av,left,right,Balanced.sgn] <;> ring

private lemma cauchy {a b c d e f k : ℝ} (hk : 0 ≤ k) (hk' : k^2 = 1/2)
    (s : Bool) :
    (a*d+Balanced.sgn s*(b*(e+f)+c*(e-f))/2)^2 ≤
      (a^2+k*(b^2+c^2))*(d^2+k*(e^2+f^2)) := by
  have h : ((b*(e+f)+c*(e-f))/2)^2 ≤ (k*(b^2+c^2))*(k*(e^2+f^2)) := by
    rw [mul_mul_mul_comm k _ k,← sq,hk']
    linarith only [sq_nonneg (b*(e-f)-c*(e+f))]
  have h' : (Balanced.sgn s*(b*(e+f)+c*(e-f))/2)^2 ≤ (k*(b^2+c^2))*(k*(e^2+f^2)) := by
    cases s <;> norm_num [Balanced.sgn] <;> linarith only [h]
  generalize Balanced.sgn s*(b*(e+f)+c*(e-f))/2 = t at *
  have l : 2*(a*d)*t ≤ a^2*(k*(e^2+f^2)) + d^2*(k*(b^2+c^2)) := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [sq_nonneg (a^2*(k*(e^2+f^2)) - d^2*(k*(b^2+c^2))),
      mul_le_mul_of_nonneg_left h' (sq_nonneg (a*d))]
  linarith only [l,h']

theorem selector_upper : HC selector (1 + 1 / √2) := by
  intro s u v hu hv
  have ht := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp : 1 < 1 + 1 / √2 := by linarith [show 0 < 1 / √2 by positivity]
  have hq : 1 + 1 / √2 ≤ 2 := by
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg 2]
  have h : (1 + 1 / √2 - 1)^2 = 1/2 := by rw [add_sub_cancel_left,div_pow,ht,one_pow]
  rw [pair_sel]
  apply le_of_sq_le_sq _ (by unfold normp; positivity)
  rw [mul_pow]
  exact (cauchy (sub_nonneg.mpr hp.le) h s).trans
    (mul_le_mul (energy hp hq hu) (energy hp hq hv)
      (add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hp.le)
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))) (sq_nonneg _))

end BaseLimit
