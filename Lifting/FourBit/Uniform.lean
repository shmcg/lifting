module

public import Lifting.FourBit.Positive
public import Lifting.FourBit.Scale
public import Lifting.Balanced.Positive

/-! # Uniform side budgets on selector words -/

@[expose] public section
noncomputable section
namespace FourBit.Positive
open Finset
open scoped BigOperators
variable {n : ℕ}

def budget (n : ℕ) (u : Side n → ℝ) : ℝ := Balanced.Positive.normp p u

theorem budget_zero (u : Side 0 → ℝ) (hu : ∀ x, 0 ≤ u x) :
    budget 0 u = u Fin.elim0 :=
  Balanced.Positive.zero_norm config.p1 u hu _

theorem budget_nonneg (u : Side n → ℝ) : 0 ≤ budget n u := by
  unfold budget Balanced.Positive.normp
  positivity

theorem budget_le_l2 (u : Side n → ℝ) :
    budget n u ≤ Real.sqrt (𝔼 x, u x ^ 2) := by
  let : Balanced.Positive.Config := config
  apply Real.le_sqrt_of_sq_le
  have h := Balanced.Positive.lp_sq_le (Balanced.Positive.unif_law _) u
  rw [Balanced.Positive.lp_eq_normp, Balanced.Positive.en, Balanced.Positive.avg_unif] at h
  exact h

theorem budget_mul_le_l2 (u v : Side n → ℝ) :
    budget n u * budget n v ≤ Real.sqrt (𝔼 x, u x ^ 2) * Real.sqrt (𝔼 y, v y ^ 2) :=
  mul_le_mul (budget_le_l2 u) (budget_le_l2 v) (budget_nonneg v) (Real.sqrt_nonneg _)

end FourBit.Positive
