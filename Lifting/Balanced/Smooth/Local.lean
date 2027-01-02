module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # One-coordinate estimates for the random switch

Energies are scalar and can be added over columns. In the conditional
estimates the first two moments refer to X given Y=y. The branch
conditioning on W_c in X has no flags.
-/

noncomputable section
namespace SmoothLift.Local

open Real

def tilt₁ (ε u : ℝ) := ε * min 1 u
def tilt₂ (ε u : ℝ) := tilt₁ ε u / (u * (1 + 4 * ε))

/-- Conditional second moment for probability p of the Y tag. -/
def second (p m V y : ℝ) := p * y^2 + (1-p) * (V+m^2)
def mean (p m y : ℝ) := p*y + (1-p)*m
def varMix (p m V y : ℝ) := (1-p)*(V + p*(y-m)^2)

/-- Two weighted flag energies, p=a/b, q=b/c. -/
def weighted (p q m V y s t : ℝ) :=
  (mean q m (mean p m y))^2 + exp t * varMix q m V (mean p m y) +
    exp (-s) * (q + exp t * (1-q)) * (q * varMix p m V y)

theorem tilt_bounds {ε u : ℝ} (he : 0 < ε) (hu : 0 < u) :
    0 < tilt₁ ε u ∧ tilt₁ ε u ≤ ε ∧ 0 < tilt₂ ε u ∧ tilt₂ ε u ≤ ε := by
  have hs : 0 < tilt₁ ε u := mul_pos he (lt_min one_pos hu)
  refine ⟨hs, ?_, ?_, ?_⟩
  · simpa [tilt₁] using mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) u) he.le
  · exact div_pos hs (by positivity)
  · apply (div_le_iff₀ (by positivity : 0 < u * (1 + 4 * ε))).2
    unfold tilt₁
    apply mul_le_mul_of_nonneg_left _ he.le
    exact le_trans (min_le_right 1 u) (by nlinarith)

/-- Savings from the first tilt pay for the second one. -/
theorem tilt_pay {ε u : ℝ} (he : 0 < ε) (he' : ε ≤ 1/8) (hu : 0 < u) :
    (exp (tilt₂ ε u) - 1) * u ≤ 1 - exp (-tilt₁ ε u) := by
  obtain ⟨hs, hs', ht, ht'⟩ := tilt_bounds he hu
  set s := tilt₁ ε u
  set t := tilt₂ ε u
  have h1 : exp t - 1 ≤ t * exp t := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (exp_pos t).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  have h2 : s * exp (-s) ≤ 1 - exp (-s) := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp s) (exp_pos (-s)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith
  have h3 : exp t ≤ (1+4*ε)*exp (-s) := by
    have h : 1 ≤ (1+4*ε)*exp (-(s+t)) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (-(s+t))) (by positivity))
      nlinarith [mul_le_mul_of_nonneg_left (show s+t ≤ 2*ε by linarith) he.le]
    have hh := mul_le_mul_of_nonneg_right h (exp_pos t).le
    rwa [one_mul, mul_assoc, ← Real.exp_add, show -(s+t)+t = -s by ring] at hh
  have htus : t * (u * (1+4*ε)) = s := div_mul_cancel₀ _ (by positivity)
  calc
    (exp t - 1) * u ≤ t * exp t * u := mul_le_mul_of_nonneg_right h1 hu.le
    _ ≤ t * ((1+4*ε)*exp (-s)) * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 ht.le) hu.le
    _ = t * (u * (1+4*ε)) * exp (-s) := by ring
    _ = s * exp (-s) := by rw [htus]
    _ ≤ _ := h2

theorem tilt_cutoff {ε u L L' P : ℝ} (he : 0 < ε) (he' : ε ≤ 1/8) (hu : 0 < u)
    (hp : 0 ≤ P) (hL : L ≤ P) (hL' : (1+8*ε)*u*P ≤ L') :
    exp (tilt₁ ε u * L - tilt₂ ε u * L') ≤ exp (-(ε^2)*P*min 1 u) := by
  obtain ⟨hs, _, ht, _⟩ := tilt_bounds he hu
  apply exp_le_exp.mpr
  apply le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hL hs.le)
    (mul_le_mul_of_nonneg_left hL' ht.le))
  have hc : (1+ε)*(1+4*ε) ≤ 1+8*ε := by nlinarith
  have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ tilt₂ ε u * u * P by positivity)
  have hid : tilt₂ ε u * (u * (1+4*ε)) = tilt₁ ε u := div_mul_cancel₀ _ (by positivity)
  have e : ε * tilt₁ ε u * P = ε^2*P*min 1 u := by unfold tilt₁; ring
  linarith only [h, congrArg (fun x => x * ((1+ε)*P)) hid, e]

theorem second_split (p m V y : ℝ) :
    second p m V y = (mean p m y)^2 + varMix p m V y := by
  unfold second mean varMix
  ring

theorem flag_energy (p m V y : ℝ) :
    p * (y - mean p m y)^2 + (1-p)*(V+(m-mean p m y)^2) = varMix p m V y := by
  unfold mean varMix
  ring

/-- A first flag vanishes on X. Hence for a component v on Y its
second flag has exactly 1-q times its energy. -/
theorem second_flag_from_first (q v : ℝ) :
    q*(v-q*v)^2 + (1-q)*(0-q*v)^2 = (1-q)*(q*v^2) := by ring

theorem conserve (p q m V y : ℝ) :
    second (q*p) m V y =
    (mean q m (mean p m y))^2 + varMix q m V (mean p m y) + q*varMix p m V y := by
  unfold second varMix mean
  ring

theorem second_only_cost {p q m V y : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (hq : 0 < q) (hq' : q ≤ 1) :
    varMix q m V (mean p m y) ≤ (1-q)/(q*(1-p)) * (q*varMix p m V y) := by
  have hp1 := sub_pos.mpr hp'
  have hq1 := sub_nonneg.mpr hq'
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h : 0 ≤ (1-q) * q * (1-p) * p * (1-q*p) * (y-m)^2 := by
    have : 0 ≤ 1-q*p := by nlinarith
    positivity
  unfold varMix mean
  linarith only [h]

theorem conditional {p q m V y ε u : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (hq : 0 < q) (hq' : q ≤ 1) (hV : 0 ≤ V)
    (he : 0 < ε) (he' : ε ≤ 1/8) (hu : 0 < u)
    (hr : (1-q)/(q*(1-p)) + (1-q) ≤ u) :
    weighted p q m V y (tilt₁ ε u) (tilt₂ ε u) ≤ second (q*p) m V y := by
  obtain ⟨hs, _, ht, _⟩ := tilt_bounds he hu
  have hpay := tilt_pay he he' hu
  set s := tilt₁ ε u
  set t := tilt₂ ε u
  have hD : 0 ≤ q * varMix p m V y := by
    unfold varMix
    have := sub_pos.mpr hp'
    positivity
  have hcost : varMix q m V (mean p m y) + exp (-s)*(1-q)*(q*varMix p m V y)
      ≤ u*(q*varMix p m V y) := by
    have hs1 : exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have heq := mul_le_mul_of_nonneg_right hs1 (sub_nonneg.mpr hq')
    have heq' := mul_le_mul_of_nonneg_right
      (show (1-q)/(q*(1-p)) + exp (-s)*(1-q) ≤ u by linarith) hD
    linarith only [heq', second_only_cost (m:=m) (V:=V) (y:=y) hp hp' hq hq']
  have ht1 : 0 ≤ exp t - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht.le)
  unfold weighted
  rw [conserve]
  linarith only [mul_le_mul_of_nonneg_left hcost ht1,
    mul_le_mul_of_nonneg_right hpay hD]

/-- The actual time ratios satisfy the upper bound used for both tilts. -/
theorem ratio_cost {a b c h : ℝ} (ha : 1/4 ≤ a) (hab : a < b)
    (hbc : b < c) (hh : 0 < h) (hh' : h ≤ b-a) :
    (1-b/c)/((b/c)*(1-a/b)) + (1-b/c) ≤ (c-b)*(1/h+4) := by
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  have hba : 0 < b-a := by linarith
  have hcb : 0 < c-b := by linarith
  have e : (b/c)*(1-a/b) = (b-a)/c := by field_simp
  rw [e, show 1-b/c = (c-b)/c by field_simp,
    div_div_div_cancel_right₀ hc.ne', mul_add, ← mul_one_div]
  apply add_le_add (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hh hh') hcb.le)
  rw [div_le_iff₀ hc]
  nlinarith [mul_nonneg hcb.le (show 0 ≤ 4*c-1 by linarith)]

/-- Unconditional variance lost to the first flag.
Here X2, Y2 denote input variances, T2 the variance of the
conditional X-mean given Y, C its covariance with the Y input, and
m the difference of input means. -/
def lost (a b X2 Y2 T2 C m : ℝ) :=
  (b-a) * (X2 - T2 + (a/b)*(Y2 + T2 - 2*C + m^2))

def mixtureVar (a X2 Y2 m : ℝ) :=
  (1-a)*X2 + a*Y2 + a*(1-a)*m^2

theorem lost_lower {a b ρ X2 Y2 T2 C m : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (hr : 0 ≤ ρ) (hr' : ρ < 1) (hX : 0 ≤ X2) (hY : 0 ≤ Y2)
    (hT : T2 ≤ ρ^2 * X2) (hC : 2*C ≤ ρ*(X2+Y2)) :
    (b-a)*(1-ρ)*mixtureVar a X2 Y2 m ≤ lost a b X2 Y2 T2 C m := by
  have hab' : 0 < b := by linarith
  have hu : 0 ≤ a/b := by positivity
  have hu' : a/b ≤ 1 := (div_le_one hab').mpr hab.le
  have hua : a ≤ a/b := by rw [le_div_iff₀ hab']; nlinarith
  have hT' : T2 ≤ ρ*X2 := le_trans hT (mul_le_mul_of_nonneg_right (by nlinarith) hX)
  unfold lost mixtureVar
  rw [mul_assoc (b-a)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hab.le)
  have h1 : (1-a)*X2 + a*Y2 + a*(1-a)*m^2 ≤ X2 + (a/b)*Y2 + (a/b)*m^2 := by
    linarith only [mul_nonneg ha.le hX, mul_le_mul_of_nonneg_right hua hY,
      mul_le_mul_of_nonneg_right (show a*(1-a) ≤ a/b by nlinarith) (sq_nonneg m)]
  linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hr'.le),
    mul_le_mul_of_nonneg_left hT' (sub_nonneg.mpr hu'),
    mul_le_mul_of_nonneg_left hC hu, show 0 ≤ (a/b)*ρ*m^2 by positivity]

def degreeTilt (a b ρ : ℝ) := log (1 + (1 - exp (-1))*(1-ρ)*(b-a))

/-- M₀,M₁ are squared means in the two branches and V₀,V₁ are their
variance energies. The constant part of the no-flag branch is preserved.
The four outputs carry the indicated degree and flag weights. -/
theorem degree_energy {a b ρ E V M₀ M₁ V₀ V₁ : ℝ}
    (hab : a < b) (hr : ρ < 1) (hV₁ : 0 ≤ V₁)
    (hE : E = M₀ + V₀ + M₁ + V₁)
    (hvar : V₀ + V₁ ≤ V)
    (hgap : (b-a)*(1-ρ)*V ≤ M₁+V₁) :
    M₀ + exp (degreeTilt a b ρ)*V₀ +
       exp (-1)*(M₁ + exp (degreeTilt a b ρ)*V₁) ≤ E := by
  have ha := sub_pos.mpr hab
  have hb := sub_pos.mpr hr
  have hp : 0 ≤ 1 - exp (-1) := sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num))
  have hs : V₀ + exp (-1)*V₁ ≤ V := by linarith [mul_nonneg hp hV₁]
  unfold degreeTilt
  rw [Real.exp_log (by positivity)]
  linarith only [hE, mul_le_mul_of_nonneg_left hgap hp,
    mul_le_mul_of_nonneg_left hs (show 0 ≤ (1-exp (-1))*(1-ρ)*(b-a) by positivity)]

end SmoothLift.Local
