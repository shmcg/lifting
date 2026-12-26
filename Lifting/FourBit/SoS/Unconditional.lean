module

public import Lifting.FourBit.Gadget
public import Lifting.FourBit.SoS.Local
public import Lifting.FourBit.SoS.Tensor

/-! ## From the conditional X-moments to the one-coordinate degree estimate

The spectral hypothesis concerns only the variance of the conditional mean.
We charge degree one for every flagged row even if it has a nonzero mean.
-/

@[expose] public section

noncomputable section
namespace SOSLift.Unconditional

open Real Local Finset

variable {Y : Type*} [Fintype Y] (w : Y → ℝ)

def avg (f : Y → ℝ) := ∑ y, w y * f y
def var (f : Y → ℝ) := ∑ y, w y * (f y - avg w f)^2
def cov (f g : Y → ℝ) := ∑ y, w y * ((f y - avg w f)*(g y - avg w g))

theorem avg_sq (hw : ∑ y, w y = 1) (f : Y → ℝ) :
    ∑ y, w y * f y ^ 2 = var w f + avg w f ^2 := by
  unfold var
  have he : ∑ y, w y * (f y - avg w f)^2 =
      ∑ y, (w y * f y^2 - 2 * (w y*f y) * avg w f + w y * avg w f ^2) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, hw]
  unfold avg
  ring

theorem diff_sq (hw : ∑ y, w y = 1) (f g : Y → ℝ) :
    ∑ y, w y * (f y - g y)^2 =
      var w f + var w g - 2 * cov w f g + (avg w f-avg w g)^2 := by
  have h := avg_sq w hw (fun y => f y - g y)
  have e : avg w (fun y => f y-g y) = avg w f - avg w g := by
    simp [avg, mul_sub, sum_sub_distrib]
  rw [h, e, var, e]
  congr 1
  unfold cov var
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem cov_bound (hw : ∀ y, 0 ≤ w y) (f g : Y → ℝ) {ρ X2 : ℝ}
    (hr : 0 < ρ) (hT : var w g ≤ ρ^2 * X2) :
    2*cov w f g ≤ ρ*(X2 + var w f) := by
  have hs : 0 ≤ ∑ y, w y * (ρ * (f y - avg w f) - (g y - avg w g))^2 :=
    sum_nonneg fun y _ => mul_nonneg (hw _) (sq_nonneg _)
  have e : ∑ y, w y * (ρ * (f y - avg w f) - (g y - avg w g))^2 =
      ρ^2 * var w f - 2*ρ * cov w f g + var w g := by
    unfold var cov
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  apply le_of_mul_le_mul_left _ hr
  linarith only [e, hs, hT]

def inputVariance (m v : Y → ℝ) := avg w v + var w m
def switchedMean (a : ℝ) (m f : Y → ℝ) := mean a (avg w m) (avg w f)
def inputEnergy (a : ℝ) (m v f : Y → ℝ) :=
  ∑ y, w y * second a (m y) (v y) (f y)
def flagEnergy (a b : ℝ) (m v f : Y → ℝ) :=
  b * ∑ y, w y * varMix (a/b) (m y) (v y) (f y)

theorem energy_eq (hw : ∑ y, w y = 1) (a : ℝ) (m v f : Y → ℝ) :
    inputEnergy w a m v f =
      (switchedMean w a m f)^2 +
        mixtureVar a (inputVariance w m v) (var w f) (avg w f - avg w m) := by
  have e : inputEnergy w a m v f =
      a*(∑ y, w y * f y^2) + (1-a)*(avg w v + ∑ y, w y*m y^2) := by
    unfold inputEnergy avg second
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, avg_sq w hw f, avg_sq w hw m]
  unfold switchedMean mean mixtureVar inputVariance
  ring

theorem flag_eq (hw : ∑ y, w y = 1) {a b : ℝ} (hb : 0 < b) (m v f : Y → ℝ) :
    flagEnergy w a b m v f =
      lost a b (inputVariance w m v) (var w f) (var w m)
        (cov w f m) (avg w f - avg w m) := by
  have e : flagEnergy w a b m v f =
      b*(1-a/b)*(avg w v + (a/b)*∑ y, w y * (f y - m y)^2) := by
    unfold flagEnergy avg varMix
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, diff_sq w hw, show b*(1-a/b) = b-a by field_simp]
  unfold lost inputVariance
  ring

theorem var_nn (hw : ∀ y, 0 ≤ w y) (f : Y → ℝ) : 0 ≤ var w f :=
  sum_nonneg fun _ _ => mul_nonneg (hw _) (sq_nonneg _)

/-- The X input has conditional mean m(y) and variance v(y).
The Y input has value f(y). -/
theorem gap (hw : ∀ y, 0 ≤ w y) (hw' : ∑ y, w y = 1)
    (m v f : Y → ℝ) (hv : ∀ y, 0 ≤ v y)
    {a b ρ : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (hr : 0 < ρ) (hr' : ρ < 1)
    (hspec : var w m ≤ ρ^2 * inputVariance w m v) :
    (b-a)*(1-ρ)*(inputEnergy w a m v f - (switchedMean w a m f)^2)
      ≤ flagEnergy w a b m v f := by
  have hX : 0 ≤ inputVariance w m v :=
    add_nonneg (sum_nonneg fun _ _ => mul_nonneg (hw _) (hv _)) (var_nn w hw m)
  rw [energy_eq w hw', add_sub_cancel_left, flag_eq w hw' (ha.trans hab)]
  exact lost_lower ha hab hb hr.le hr' hX (var_nn w hw f) hspec
    (cov_bound w hw f m hr hspec)

theorem weighted_degree (hw : ∀ y, 0 ≤ w y) (hw' : ∑ y, w y = 1)
    (m v f : Y → ℝ) (hv : ∀ y, 0 ≤ v y)
    {a b ρ : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (hr : 0 < ρ) (hr' : ρ < 1)
    (hspec : var w m ≤ ρ^2 * inputVariance w m v) :
    (switchedMean w a m f)^2 +
      exp (degreeTilt a b ρ) *
        (inputEnergy w a m v f - (switchedMean w a m f)^2 - flagEnergy w a b m v f) +
      exp (-1 + degreeTilt a b ρ) * flagEnergy w a b m v f ≤ inputEnergy w a m v f := by
  have hD := gap w hw hw' m v f hv ha hab hb hr hr' hspec
  have hV := var_nn w hw f
  have hX : 0 ≤ inputVariance w m v :=
    add_nonneg (sum_nonneg fun _ _ => mul_nonneg (hw _) (hv _)) (var_nn w hw m)
  have hk : 0 ≤ inputEnergy w a m v f - (switchedMean w a m f)^2 := by
    rw [energy_eq w hw', add_sub_cancel_left]
    unfold mixtureVar
    have : 0 ≤ 1-a := by linarith
    positivity
  have hD0 := le_trans (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab.le)
      (sub_nonneg.mpr hr'.le)) hk) hD
  rw [Real.exp_add, mul_assoc, ← zero_add (exp (degreeTilt a b ρ) * flagEnergy w a b m v f)]
  apply degree_energy (V:=inputEnergy w a m v f - (switchedMean w a m f)^2) hab hr' hD0 <;> linarith

open SOSLift.Gadget

def uniform : Fin 4 × Bool → ℝ := fun _ => 1/8

def fiberVar (u : Fin 4 → ℝ) (y : Fin 4 × Bool) : ℝ :=
  channel (fun i => u i ^ 2) y - channel u y ^ 2

theorem fiberVar_nn (u : Fin 4 → ℝ) (y : Fin 4 × Bool) : 0 ≤ fiberVar u y := by
  let m := channel u y
  have hh : 0 ≤ channel (fun i => (u i-m)^2) y := by
    unfold channel
    exact div_nonneg (sum_nonneg fun i _ => by split <;> positivity) (by norm_num)
  have eq : channel (fun i => (u i-m)^2) y =
      channel (fun i => u i ^ 2) y - 2*m*channel u y + m^2*channel (fun _ => 1) y := by
    unfold channel
    simp only [div_eq_mul_inv, ← mul_assoc, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> ring
  rw [eq, channel_const] at hh
  unfold fiberVar
  dsimp [m] at hh
  linarith

theorem uniform_total : ∑ y, uniform y = 1 := by
  simp [uniform]

theorem fiber_avg (u : Fin 4 → ℝ) : avg uniform (channel u) = (∑ x, u x) / 4 := by
  unfold avg uniform
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, channel_formula]
  simp [Fin.sum_univ_four]
  ring

theorem fiber_variance (u : Fin 4 → ℝ) :
    var uniform (channel u) ≤
      (1/2)*inputVariance uniform (channel u) (fiberVar u) := by
  have hX : inputVariance uniform (channel u) (fiberVar u) =
      (∑ x, (u x)^2) / 4 - ((∑ x, u x) / 4)^2 := by
    have h := avg_sq uniform uniform_total (channel u)
    rw [fiber_avg] at h
    have h2 := fiber_avg (fun i => u i ^ 2)
    unfold inputVariance avg fiberVar
    simp only [mul_sub, sum_sub_distrib]
    unfold avg at h2
    linarith
  rw [hX, mul_comm, ← div_eq_mul_one_div]
  refine le_trans ?_ (variance_bound u)
  apply le_of_eq
  unfold var
  rw [fiber_avg, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, channel_formula]
  simp [uniform, Fin.sum_univ_four]
  ring

/-- Degree tilt, specialized to the concrete four-bit gadget.
The input on the X-tag is any u, the input on the Y-tag is any f.
At each y, the first flag energy is calculated from the conditional
law on the two addresses in that fiber. -/
theorem four_address_degree (u : Fin 4 → ℝ) (f : Fin 4 × Bool → ℝ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    let M := (switchedMean uniform a (channel u) f)^2
    let E := inputEnergy uniform a (channel u) (fiberVar u) f
    let D := flagEnergy uniform a b (channel u) (fiberVar u) f
    let v := degreeTilt a b (Real.sqrt (1/2))
    M + exp v * (E-M-D) + exp (-1+v)*D ≤ E := by
  apply weighted_degree uniform (by intro y; unfold uniform; norm_num) uniform_total
    _ _ f (fiberVar_nn u) ha hab hb (by positivity)
  · rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)]
    norm_num
  · rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)]
    exact fiber_variance u

end SOSLift.Unconditional
