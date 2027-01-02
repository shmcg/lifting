import Lifting.Analytic.MaskedNorm
import Lifting.Analytic.HCThreshold

/-! A positive rectangle forces a stricter exponent bound than the spectral test. -/
noncomputable section
namespace MaskedIP
open Arbitrary Real Finset BaseLimit Balanced.Positive
open scoped BigOperators

def selected (x₀ x : Letter) : ℝ := if x = x₀ then 1 else 0

def neighbors (x₀ y : Letter) : ℝ := (1 + masked.g x₀ y) / 2

lemma selected_indicator (x₀ x : Letter) : selected x₀ x = 0 ∨ selected x₀ x = 1 := by
  unfold selected
  split <;> simp

lemma neighbors_indicator (x₀ y : Letter) : neighbors x₀ y = 0 ∨ neighbors x₀ y = 1 := by
  rcases masked.sign x₀ y with h|h <;> norm_num [neighbors,h]

lemma selected_mass (x₀ : Letter) : (𝔼 x, selected x₀ x) = 1/128 := by
  rw [Fintype.expect_eq_sum_div_card]
  norm_num [selected,Letter,Fintype.card_prod,card_v]

lemma neighbors_mass (x₀ : Letter) : (𝔼 y, neighbors x₀ y) = 1/2 := by
  simp only [neighbors,← expect_div,expect_add_distrib,Fintype.expect_const,masked.row,add_zero]

theorem rectangle (x₀ : Letter) :
    (𝔼 x, 𝔼 y, selected x₀ x * neighbors x₀ y) = 1/256 ∧
    ∀ s, (𝔼 x, 𝔼 y, selected x₀ x * neighbors x₀ y * gadget.dens s x y) =
      if s then 0 else 1/128 := by
  constructor
  · simp only [← mul_expect,← expect_mul,selected_mass,neighbors_mass]
    norm_num
  intro s
  have he (x y : Letter) :
      selected x₀ x * neighbors x₀ y * gadget.dens s x y =
        if s then 0 else 2 * (selected x₀ x * neighbors x₀ y) := by
    by_cases hx : x = x₀
    · subst x
      rw [ofBalanced_dens]
      rcases masked.sign x₀ y with h|h <;> cases s <;> norm_num [selected,neighbors,h,Balanced.sgn]
    · cases s <;> simp [selected,hx]
  simp_rw [he]
  cases s
  · simp only [Bool.false_eq_true,ite_false,← mul_expect,← expect_mul,selected_mass,neighbors_mass]
    norm_num
  · simp

private lemma ind_norm {p : ℝ} (hp : 0 < p) (u : Letter → ℝ)
    (hu : ∀ x, u x = 0 ∨ u x = 1) :
    normp p u = (𝔼 x, u x) ^ (1/p) := by
  have he (x : Letter) : |u x| ^ p = u x := by
    rcases hu x with h|h <;> simp [h,hp.ne']
  simp only [normp,he]

theorem hc_bound {p : ℝ} (hp : 0 < p) (H : HC gadget p) : 8/7 ≤ p := by
  let x₀ : Letter := (fun _ => false,false)
  have hh := H false (selected x₀) (neighbors x₀)
    (fun x => by rcases selected_indicator x₀ x with h|h <;> simp [h])
    (fun y => by rcases neighbors_indicator x₀ y with h|h <;> simp [h])
  rw [(rectangle x₀).2, ind_norm hp _ (selected_indicator x₀),
    ind_norm hp _ (neighbors_indicator x₀), selected_mass, neighbors_mass,
    ← Real.mul_rpow (by norm_num) (by norm_num)] at hh
  have ht : 1/((2:ℝ)^7) ≤ (1/((2:ℝ)^8))^(1/p) := by
    norm_num at hh ⊢
    exact hh
  have hl := Real.log_le_log (by positivity) ht
  rw [Real.log_rpow (by positivity),one_div (2^7:ℝ),one_div (2^8:ℝ),log_inv,log_inv,log_pow,log_pow] at hl
  have hp2 := (Real.log_pos (by norm_num : (1:ℝ)<2))
  push_cast at hl
  field_simp at hl
  linarith

theorem threshold_bound : (8:ℝ)/7 ≤ threshold gadget := by
  obtain ⟨hp,_,H⟩ := (threshold_least combinatorial).1
  exact hc_bound (lt_of_lt_of_le zero_lt_one hp) H

/-- Sharp norm 1/8 and failure for all p in (9/8, 8/7], even with a
length-independent prefactor and only rectangle indicators. -/
theorem obstruction :
    Combinatorial gadget ∧
    (∀ ρ : ℝ, 0 ≤ ρ → (Balanced.NormBound masked ρ ↔ 1/8 ≤ ρ)) ∧
    1 + (1:ℝ)/8 < 8/7 ∧ (8:ℝ)/7 ≤ threshold gadget ∧
    ∀ γ p C : ℝ, 1 < γ → 1 ≤ p → 0 ≤ C → Indicators gadget γ p C → 8/7 < p := by
  refine ⟨combinatorial,fun _ => norm_exact, by norm_num,threshold_bound,?_⟩
  intro γ p C hg hp hc hi
  rcases le_or_gt p 2 with h|h
  · exact threshold_bound.trans_lt (threshold_lt_of_indicators hi hg hp h hc)
  · linarith

end MaskedIP
