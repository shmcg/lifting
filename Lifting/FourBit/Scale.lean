module

public import Lifting.Balanced.PositiveTerms

/-! # Comparing the symmetric selector gain with the original four-bit gain -/

@[expose] public section
noncomputable section
namespace FourBit.Positive

def p : ℝ := 199 / 100

/-- The scale condition holds with equality while the exponent stays at 1.99. -/
@[instance_reducible] def config : Balanced.Positive.Config where
  p := p
  e := 1/27
  countScales := 864
  p1 := by norm_num [p]
  p2 := by norm_num [p]
  e0 := by norm_num
  e1 := by norm_num
  he := by norm_num

def scaleRatio : ℝ := (2 : ℝ) ^ (100 : ℝ)

private theorem scaleRatio_eq : scaleRatio = (2:ℝ) ^ (100:ℕ) := by
  unfold scaleRatio
  rw [← Real.rpow_natCast]
  norm_num

theorem scaleRatio_one : 1 ≤ scaleRatio := Real.one_le_rpow (by norm_num) (by norm_num)

/-- Number of terms used in the original four-bit gain. -/
def countScales : ℕ := 900

theorem countScales_pos : 0 < countScales := by decide

/-- Original gain, retained for the earlier recovery and lifting statements. -/
def gain : ℝ := 1 + 1 / (16000 * (scaleRatio^countScales)^2)

theorem gain_gt : 1 < gain := by
  have hr : 0 < scaleRatio := lt_of_lt_of_le zero_lt_one scaleRatio_one
  unfold gain
  exact lt_add_of_pos_right _ (by positivity)

/-- The gain also covers the explicit value in the paper. -/
theorem paper_gain_le : 1 + (8:ℝ)⁻¹ ^ (65536:ℕ) ≤ gain := by
  have hr : 0 < scaleRatio := lt_of_lt_of_le zero_lt_one scaleRatio_one
  rw [inv_pow, ← one_div, gain]
  refine add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) ?_)
  calc
    _ ≤ (2:ℝ)^14 * (scaleRatio^countScales)^2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ = (2:ℝ)^(14+100*(countScales*2)) := by
      rw [scaleRatio_eq, ← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ (2:ℝ)^(3*65536) :=
      pow_le_pow_right₀ (by norm_num) (by decide)
    _ = (8:ℝ)^65536 := by rw [pow_mul, show (2:ℝ)^3 = 8 by norm_num]

/-- The symmetric pairing permits 864 scales at the original exponent. -/
def selectorGain : ℝ := @Balanced.Positive.gain config

private theorem selectorGain_formula :
    selectorGain = 1 + 1 / (432 * (scaleRatio^864)^2) := by
  have h : @Balanced.Positive.scaleRatio config = scaleRatio := by
    change (2:ℝ)^((2-p)⁻¹) = _
    norm_num [p, scaleRatio]
  change 1 + ((1:ℝ)/27) / (16 * ((@Balanced.Positive.scaleRatio config)^864)^2) = _
  rw [h, div_div, ← mul_assoc, show (27:ℝ)*16 = 432 by norm_num]

theorem selectorGain_eq : selectorGain = 1 + 1 / (432 * (2:ℝ)^172800) := by
  rw [selectorGain_formula, scaleRatio_eq, ← pow_mul, ← pow_mul]

theorem gain_lt_selectorGain : gain < selectorGain := by
  have hr : 0 < scaleRatio := zero_lt_one.trans_le scaleRatio_one
  rw [gain, selectorGain_formula]
  refine add_lt_add_right (one_div_lt_one_div_of_lt (by positivity) ?_) _
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by norm_num)
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ scaleRatio_one (by decide)) _)
    (by norm_num) (by positivity)

theorem selectorGain_gt : 1 < selectorGain := gain_gt.trans gain_lt_selectorGain

end FourBit.Positive
