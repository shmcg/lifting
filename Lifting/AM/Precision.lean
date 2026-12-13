/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.AmplifyRank
public import Lifting.AM.Composition
public import Lifting.AM.Cost
public import Lifting.AM.Growth
public import Lifting.AM.Step
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arthur–Merlin lower bounds for Disjointness with small soundness

For t = log₂ N, completeness 2/3 and soundness 2^(-t^α), the limsup of
the ratio of the cost to t^(1+α/2) is at least one whenever 0 < α < 2.
The proof uses masked inner product at its optimal cost with polynomially
small soundness and iterates the block reduction.
-/

public noncomputable section

namespace Cslib.Communication.Hierarchy.AM

open Filter

private def inner (m : ℕ) : ℕ := minCost (1/2) (1/(m:ℝ)^10) (masked m)

private theorem inner_spec (m : ℕ) :
    Has (inner m) (1/2) (1/(m:ℝ)^10) (masked m) :=
  minCost_spec (by norm_num) (by positivity) _

private theorem inner_lower (rigid : WalshRigidity) :
    ∃ C : ℕ, ∀ᶠ m in atTop, m ≤ C * (inner m + 1)^2 := by
  obtain ⟨C, hC⟩ := masked_lower rigid
  refine ⟨C*4, ?_⟩
  filter_upwards [eventually_ge_atTop 16] with m hm
  have he : 1/(m:ℝ)^10 ≤ 1/16 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have ha : 16 ≤ (m:ℝ) := by exact_mod_cast hm
    exact le_trans (by norm_num : (16:ℝ) ≤ 16^10)
      (pow_le_pow_left₀ (by norm_num) ha _)
  apply (hC _ _ hm ((inner_spec m).relax le_rfl he).boost_half).trans
  calc
    _ ≤ C * (2*(inner m + 1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring

private theorem inner_upper (m : ℕ) : inner m ≤ m + 1 :=
  minCost_upper (by norm_num) (by positivity) _ (by simp [Side, Word, pow_succ])

/-- For log-width t and soundness exponent h(t) between the logarithmic
and quadratic scales, every leading constant below one holds infinitely often.
The integer ratio b/a gives the square of the desired constant. -/
theorem disj_sharp (rigid : WalshRigidity) (h : ℕ → ℕ)
    (hh : ∀ c : ℕ, ∀ᶠ t in atTop, c * Nat.clog 2 t ≤ h t ∧ c * h t ≤ t^2)
    (a b : ℕ) (hb : 0 < b) (hab : b < a) (T : ℕ) :
    ∃ t ≥ T, ∀ c, Has c (2/3) (1/(2:ℝ)^(h t)) (disj (2^t)) → b*t^2*h t ≤ a*c^2 := by
  let A (t : ℕ) := minCost (2/3) (1/(2:ℝ)^(h t)) (disj (2^t))
  obtain ⟨C, hlo⟩ := inner_lower rigid
  have step : ∀ᶠ m in atTop, ∀ r t : ℕ, 1 ≤ r → r ≤ m^2 →
      40 * Nat.clog 2 m ≤ r → inner m + 40 * Nat.clog 2 m ≤ t →
      r + 40 * Nat.clog 2 m ≤ h t → inner (r*m) ≤ r + A t := by
    filter_upwards [eventually_ge_atTop 1024] with m hm
    intro r t hr hrm hrlo ht hs
    have hout : Has (A t) (2/3) (1/(2:ℝ)^(h t)) (disj (2^t)) :=
      minCost_spec (by norm_num) (by positivity) _
    exact (disj_step hm hr hrm hrlo ht hs (inner_spec m) hout).cost_le
  obtain ⟨t, ht, bound⟩ := growth_disj inner A h C hlo (Eventually.of_forall inner_upper)
    hh step a b hb hab T
  exact ⟨t, ht, fun _ hc => bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc.cost_le _))⟩

/-- Soundness 1/N forces a lower bound of (log₂ N)^(3/2), with every
smaller leading constant, infinitely often on powers of two. -/
theorem disj_inverse (rigid : WalshRigidity) (a b : ℕ) (hb : 0 < b) (hab : b < a) (T : ℕ) :
    ∃ t ≥ T, ∀ c, Has c (2/3) (1/(2:ℝ)^t) (disj (2^t)) → b*t^3 ≤ a*c^2 := by
  obtain ⟨t, ht, h⟩ := disj_sharp rigid id linear_window a b hb hab T
  refine ⟨t, ht, fun c hc => ?_⟩
  rw [pow_succ t 2, ← Nat.mul_assoc]
  exact h c hc

/-- The full real-power tradeoff with the sharp lower leading constant.
No monotonicity of the minimum cost in the error parameter is assumed. -/
theorem disj_power (rigid : WalshRigidity)
    (α : ℝ) (hα : 0 < α) (h2 : α < 2) (η : ℝ) (hη : 0 < η) (hη' : η < 1) (T : ℕ) :
    ∃ t ≥ T, ∀ c, Has c (2/3) (1/(2:ℝ)^((t:ℝ)^α)) (disj (2^t)) →
      η * (t:ℝ)^(1+α/2) ≤ (c:ℝ) := by
  let h (t : ℕ) := ⌊(t:ℝ)^α⌋₊
  let A (t : ℕ) := minCost (2/3) (1/(2:ℝ)^(h t)) (disj (2^t))
  have H (a b : ℕ) (hb : 0 < b) (hab : b < a) (N : ℕ) :
      ∃ t ≥ N, b*t^2*⌊(t:ℝ)^α⌋₊ ≤ a*(A t)^2 := by
    obtain ⟨t, ht, hl⟩ := disj_sharp rigid h (power_window α hα h2) a b hb hab N
    exact ⟨t, ht, hl (A t) (minCost_spec (by norm_num) (by positivity) _)⟩
  obtain ⟨t, ht, bound⟩ := power_lower A α hα H η hη hη' T
  refine ⟨t, ht, fun c hc => bound.trans (Nat.cast_le.mpr ?_)⟩
  have hs : 1/(2:ℝ)^((t:ℝ)^α) ≤ 1/(2:ℝ)^(h t) := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
  exact (hc.relax le_rfl hs).cost_le

end Cslib.Communication.Hierarchy.AM
