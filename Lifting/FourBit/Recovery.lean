module

public import Lifting.FourBit.Uniform
public import Lifting.FourBit.Pair
public import Lifting.FourBit.Fiber

/-! # Positive recovery for the four-bit gadget

Averaging both orientations gives a contraction of 3/4. The balanced
one-coordinate estimate then applies at the original exponent 199/100.
-/

@[expose] public section
noncomputable section
namespace FourBit.Positive
open Finset
open scoped BigOperators

variable {n : ℕ}

/-- The local estimate also holds on arbitrary finite suffix spaces. -/
theorem balanced_step : Balanced.Positive.Step SOSLift.selector selectorGain p := by
  apply Balanced.Positive.step_fixed (cfg := config) pairing <;>
    norm_num [Balanced.Positive.a, Balanced.Positive.biasCost,
      show @Balanced.Positive.Config.e config = (1:ℝ)/27 from rfl,
      show @Balanced.Positive.Config.p config = p from rfl, p]

/-- Reduce the charge per literal without changing the factorization. -/
private theorem step_le {γ : ℝ} (hγ : 1 < γ) (hle : γ ≤ selectorGain) :
    Balanced.Positive.Step SOSLift.selector γ p := by
  intro α β _ _ _ _ u v hu hv
  obtain ⟨S⟩ := balanced_step u v hu hv
  let := S.fin
  refine ⟨⟨S.I, S.fin, S.a, S.w, S.A, S.B, S.hw, S.hA, S.hB, S.eq, ?_⟩⟩
  intro b
  refine (sum_le_sum fun j _ => ?_).trans (S.cost b)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_lt_one.trans hγ).le hle _) (mul_nonneg (S.hw j) (lit_nn _ _))) ?_
  unfold Balanced.Positive.normp
  positivity

/-- The four-bit step at the original gain. -/
theorem step : Step gain budget :=
  Balanced.Positive.word_step (step_le gain_gt gain_lt_selectorGain.le)

theorem recovery_strong (u v : Side n → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    Nonempty (Expansion (prof (fun x y => u x * v y)) selectorGain (budget n u * budget n v)) :=
  tensorize selectorGain (zero_lt_one.trans selectorGain_gt).le budget budget_zero
    (Balanced.Positive.word_step balanced_step) n u v hu hv

theorem recovery (u v : Side n → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    Nonempty (Expansion (prof (fun x y => u x * v y)) gain (budget n u * budget n v)) :=
  tensorize gain (zero_lt_one.trans gain_gt).le budget budget_zero step n u v hu hv

/-- Collect all occurrences of each partial assignment. This does not use the
output word, so the coefficients work simultaneously on all fibers. -/
theorem collect {f : Word n → ℝ} {γ C : ℝ} (E : Expansion f γ C) :
    ∃ c : Cube n → ℝ, (∀ a, 0 ≤ c a) ∧ (∀ z, f z = ∑ a, c a * hit a z) ∧
      ∀ z, (∑ a, γ ^ width a * (c a * hit a z)) ≤ C := by
  let := E.fin
  let c (a : Cube n) := ∑ i, if E.cube i = a then E.coeff i else 0
  have h (g : Cube n → ℝ) : (∑ a, c a * g a) = ∑ i, E.coeff i * g (E.cube i) := by
    simp only [c, sum_mul]
    rw [sum_comm]
    simp [ite_mul]
  refine ⟨c, fun a => sum_nonneg (fun i _ => ?_), fun z =>
    (E.exact_sum z).trans (h (fun a => hit a z)).symm, fun z => ?_⟩
  · split
    · exact E.nn i
    · exact le_rfl
  · simp_rw [mul_left_comm (γ ^ width _) (c _) (hit _ z)]
    rw [h (fun a => γ ^ width a * hit a z)]
    simpa only [mul_left_comm (γ ^ width _) (E.coeff _) (hit _ z)] using E.bound z

/-- The positive recovery theorem, including the exact uniform fiber mean,
the pointwise Lp price and the comparison to normalized L2 norms. -/
theorem positiveRecovery_strong (u v : Side n → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    ∃ c : Cube n → ℝ, (∀ a, 0 ≤ c a) ∧
      (∀ z, (∑ y, ∑ x, if word x y = z then u x * v y else 0) / 8 ^ n =
        ∑ a, c a * hit a z) ∧
      (∀ z, (∑ a, selectorGain ^ width a * (c a * hit a z)) ≤ budget n u * budget n v) ∧
      budget n u * budget n v ≤ Real.sqrt (𝔼 x, u x ^ 2) * Real.sqrt (𝔼 y, v y ^ 2) := by
  obtain ⟨c, hc, he, hb⟩ := collect (recovery_strong u v hu hv).some
  exact ⟨c, hc, fun z => (prof_eq_fiber (fun x y => u x * v y) z).symm.trans (he z),
    hb, budget_mul_le_l2 u v⟩

/-- Recovery at the original gain. -/
theorem positiveRecovery (u v : Side n → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    ∃ c : Cube n → ℝ, (∀ a, 0 ≤ c a) ∧
      (∀ z, (∑ y, ∑ x, if word x y = z then u x * v y else 0) / 8 ^ n =
        ∑ a, c a * hit a z) ∧
      (∀ z, (∑ a, gain ^ width a * (c a * hit a z)) ≤ budget n u * budget n v) ∧
      budget n u * budget n v ≤ Real.sqrt (𝔼 x, u x ^ 2) * Real.sqrt (𝔼 y, v y ^ 2) := by
  obtain ⟨c, hc, he, hb⟩ := collect (recovery u v hu hv).some
  exact ⟨c, hc, fun z => (prof_eq_fiber (fun x y => u x * v y) z).symm.trans (he z),
    hb, budget_mul_le_l2 u v⟩

end FourBit.Positive
