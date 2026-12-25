module

public import Lifting.FourBit.Basic

/-! # Parameters for the average over cut-offs -/

@[expose] public section
noncomputable section
namespace FourBit.Positive

def scaleRatio : ℝ := (2 : ℝ) ^ (100 : ℝ)

theorem scaleRatio_one : 1 ≤ scaleRatio := Real.one_le_rpow (by norm_num) (by norm_num)

/-- Number of terms of the geometric average. -/
def countScales : ℕ := 900

theorem countScales_pos : 0 < countScales := by decide

/-- The cut-off for a particular term of the average. -/
def cut (T : ℝ) (j : Fin countScales) : ℝ := min (scaleRatio ^ (j:ℕ) * T) (4/5)

theorem cut_bounds {T : ℝ} (hT : 0 ≤ T) (j : Fin countScales) :
    0 ≤ cut T j ∧ cut T j ≤ 4/5 := by
  have hr : 0 ≤ scaleRatio := le_trans zero_le_one scaleRatio_one
  unfold cut
  exact ⟨le_min (by positivity) (by norm_num), min_le_right _ _⟩

/-- An absolute multiplier, independent of the masses and the suffix size. -/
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
  have ha : scaleRatio = (2:ℝ) ^ (100:ℕ) := by
    unfold scaleRatio
    rw [← Real.rpow_natCast]
    norm_num
  calc
    _ ≤ (2:ℝ)^14 * (scaleRatio^countScales)^2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ = (2:ℝ)^(14+100*(countScales*2)) := by
      rw [ha, ← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ (2:ℝ)^(3*65536) :=
      pow_le_pow_right₀ (by norm_num) (by decide)
    _ = (8:ℝ)^65536 := by rw [pow_mul, show (2:ℝ)^3 = 8 by norm_num]

variable {α : Type} [Fintype α]

/-- Common factors use the second moment, while the two literal factors
are charged their squared Lp norms and the premium for fixing one bit. -/
def sideEnergy (μ f : α → ℝ) (l : ℝ) : ℝ :=
  let H := fun x => max l |f x|
  (en μ (fun x => 1-l*H x) + en μ (fun x => H x-l))/(1-l^2) +
    gain * ((lp μ (fun x => H x + f x))^2 + (lp μ (fun x => H x - f x))^2)/2

end FourBit.Positive
