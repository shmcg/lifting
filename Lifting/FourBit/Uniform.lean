module

public import Lifting.FourBit.Norm
public import Lifting.FourBit.Scale
public import Lifting.FourBit.Cost

/-!
# Uniform side budgets

Averaging the first symbol and then the suffix preserves the uniform
probability norm. This also handles the empty word in the induction.
-/

@[expose] public section
noncomputable section
namespace FourBit.Positive
open Finset
open scoped BigOperators
variable {n : ℕ}

def budget (n : ℕ) (u : Side n → ℝ) : ℝ := lp (unif (Side n)) u

def slices (u : Side (n+1) → ℝ) (x : Side n) (i : Fin 4) : ℝ := u (cons i x)

theorem avg_unif {α : Type} [Fintype α] (f : α → ℝ) :
    avg (unif α) f = 𝔼 x, f x := by
  rw [Fintype.expect_eq_sum_div_card, avg]
  unfold unif
  rw [← mul_sum, div_eq_mul_inv, mul_comm]

theorem whole_slices (u : Side (n+1) → ℝ) :
    whole (unif (Side n)) (slices u) = budget (n+1) u := by
  unfold whole budget lp mom
  rw [avg_unif, avg_unif]
  congr 1
  have h (x : Side n) : mean (fun i => |slices u x i| ^ p) =
      𝔼 i : Fin 4, |u (cons i x)| ^ p := by
    rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [mean, slices]
  simp_rw [h]
  rw [expect_comm, ← expect_product', univ_product_univ]
  exact Fintype.expect_equiv (Fin.consEquiv fun _ => Fin 4) _ _ (fun _ => rfl)

theorem budget_zero (u : Side 0 → ℝ) (hu : ∀ x, 0 ≤ u x) :
    budget 0 u = u Fin.elim0 := by
  have h (x : Side 0) : x = Fin.elim0 := Subsingleton.elim _ _
  rw [budget, lp, mom, avg_unif]
  simp only [h, Fintype.expect_const, abs_of_nonneg (hu _)]
  rw [one_div, Real.rpow_rpow_inv (hu _) (by norm_num [p])]

theorem budget_nonneg (u : Side n → ℝ) : 0 ≤ budget n u :=
  lp_nonneg (unif_law _) u

theorem budget_le_l2 (u : Side n → ℝ) :
    budget n u ≤ Real.sqrt (𝔼 x, u x ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  rw [← avg_unif]
  exact lp_sq_le (unif_law _) u

theorem budget_mul_le_l2 (u v : Side n → ℝ) :
    budget n u * budget n v ≤ Real.sqrt (𝔼 x, u x ^ 2) * Real.sqrt (𝔼 y, v y ^ 2) :=
  mul_le_mul (budget_le_l2 u) (budget_le_l2 v) (budget_nonneg v) (Real.sqrt_nonneg _)

end FourBit.Positive
