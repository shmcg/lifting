module

public import Lifting.Balanced.Smooth.Iteration
public import Lifting.Balanced.Smooth.SwitchOps
public import Lifting.Balanced.Smooth.Tower
public import Lifting.Balanced.Smooth.Stack
public import Lifting.Balanced.Smooth.SwitchGram

@[expose] public section

/-! The concrete sequence of positive targets and correction times. -/

noncomputable section
namespace SmoothLift.Corrected
set_option linter.concreteInstances false
variable [sys : System]
open Matrix Finset Switch
open scoped MatrixOrder
variable {n : ℕ} {r j : Type} [Fintype r] [DecidableEq r] [Fintype j]
def time (m i : ℕ) : ℝ := 1/2 + ∑ l ∈ range i, Scales.k m (l+1)
def η (m : ℕ) : ℝ := 64 * (1/2 : ℝ)^((2^m / 4096 : ℕ))
def U (S : W n → Matrix r r ℝ) (m i : ℕ) :=
  Kmat (1/2) (time m i) S + η m • (1 : W n → Matrix r r ℝ)

section
omit sys
lemma time_zero (m : ℕ) : time m 0 = 1/2 := by simp [time]
lemma time_succ (m i : ℕ) : time m (i+1) = time m i + Scales.k m (i+1) := by
  simp only [time, sum_range_succ, add_assoc]

lemma time_lo (m i : ℕ) : 1/2 ≤ time m i :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => (Scales.kpos _ _).le)

lemma time_hi (m : ℕ) : time m (m+1) < 5/8 := by
  unfold time
  linarith [Scales.correction_time m]

lemma time_pos (m i : ℕ) : 0 < time m i := by linarith [time_lo m i]

lemma time_strict (m i : ℕ) : time m i < time m (i+1) := by
  rw [time_succ]
  exact lt_add_of_pos_right _ (Scales.kpos _ _)

lemma last_length (m : ℕ) : time m (m+1) - time m m = 1/32 := by
  rw [time_succ, add_sub_cancel_left, (Scales.last_lengths m).2]

lemma η_pos (m : ℕ) : 0 < η m := by unfold η; positivity
end

omit [Fintype r] in
lemma initial (S : W n → Matrix r r ℝ) (m : ℕ) :
    U S m 0 = S + η m • (1 : W n → Matrix r r ℝ) := by
  rw [U, time_zero, Kmat_self _ (by norm_num)]

omit [Fintype r] in
lemma evolves (S : W n → Matrix r r ℝ) (m i : ℕ) :
    Kmat (time m i) (time m (i+1)) (U S m i) = U S m (i+1) := by
  rw [U, Kmat_add, tower_Kmat _ _ _ (time_pos m i), Kmat_smul]
  have h : Kmat (time m i) (time m (i+1)) (1 : W n → Matrix r r ℝ) = 1 :=
    Kmat_constant _ _ _
  rw [h]
  rfl

omit [Fintype r] in
lemma target_pos (S : W n → Matrix r r ℝ) (hs : 0 ≤ S) (m i : ℕ) (x : W n) :
    (U S m i x).PosDef := by
  have h := Kmat_mono (by norm_num : (0:ℝ) ≤ 1/2) (time_lo m i) (time_pos m i) hs
  have hz : Kmat (1/2) (time m i) (0 : W n → Matrix r r ℝ) = 0 := Kmat_constant _ _ _
  rw [hz] at h
  simp only [U, Pi.add_apply, Pi.smul_apply, Pi.one_apply]
  rw [add_comm]
  exact (PosDef.one.smul (η_pos m)).add_posSemidef (h x).posSemidef

omit [Fintype r] in
lemma target_bound (S : W n → Matrix r r ℝ) (hs : S ≤ 1) (m i : ℕ) :
    U S m i ≤ (1+η m) • (1 : W n → Matrix r r ℝ) := by
  have h := Kmat_mono (by norm_num : (0:ℝ) ≤ 1/2) (time_lo m i) (time_pos m i) hs
  have ho : Kmat (1/2) (time m i) (1 : W n → Matrix r r ℝ) = 1 := Kmat_constant _ _ _
  rw [ho] at h
  rw [add_smul, one_smul]
  exact add_le_add_left h _

end SmoothLift.Corrected
