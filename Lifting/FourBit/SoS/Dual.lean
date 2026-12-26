module

public import Lifting.FourBit.SoS.Recovery

/-! # Signed witnesses for uniform SOS approximation on the Boolean cube -/

@[expose] public section

namespace SOSLift
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
variable {μ : Word ι → ℝ}

/-- Positivity on the generating squares extends to the full SOS cone. -/
theorem SOS.weighted_nonneg {g : Word ι → ℝ} (hg : SOS d g)
    (hμ : ∀ q, DegreeLT d q → 0 ≤ ∑ z, μ z * q z ^ 2) :
    0 ≤ ∑ z, μ z * g z := by
  induction hg with
  | zero => simp
  | square h => exact hμ _ h
  | add _ _ hf hg =>
    simp only [mul_add, sum_add_distrib]
    exact add_nonneg hf hg
  | @scale f a ha _ hf =>
    simp_rw [mul_left_comm (μ _) a, ← mul_sum]
    exact mul_nonneg ha hf

/-- A signed mass of total variation at most one, positive on the generating
squares, certifies a lower bound on the uniform distance to the SOS cone. -/
theorem separated_of_dual (f : Word ι → ℝ)
    (htv : ∑ z, |μ z| ≤ 1)
    (hμ : ∀ q, DegreeLT d q → 0 ≤ ∑ z, μ z * q z ^ 2) :
    Separated d f (-(∑ z, μ z * f z)) := by
  intro g hg ε he
  have hε : 0 ≤ ε := (abs_nonneg _).trans (he (fun _ => false))
  calc
    -(∑ z, μ z * f z) ≤ (∑ z, μ z * g z) - ∑ z, μ z * f z := by
      linarith [hg.weighted_nonneg hμ]
    _ = ∑ z, μ z * (g z - f z) := by simp only [mul_sub, sum_sub_distrib]
    _ ≤ ∑ z, |μ z| * ε := by
      refine sum_le_sum fun z _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (he z) (abs_nonneg _)
    _ ≤ ε := by
      rw [← sum_mul]
      simpa using mul_le_mul_of_nonneg_right htv hε

/-- Any uniformly accurate SOS representation bounds the value of the witness. -/
theorem dual_le_of_exists_sos {f : Word ι → ℝ} {ε : ℝ}
    (htv : ∑ z, |μ z| ≤ 1)
    (hμ : ∀ q, DegreeLT d q → 0 ≤ ∑ z, μ z * q z ^ 2)
    (h : ∃ g, SOS d g ∧ ∀ z, |g z - f z| ≤ ε) :
    -(∑ z, μ z * f z) ≤ ε := by
  obtain ⟨g, hg, he⟩ := h
  exact separated_of_dual f htv hμ g hg ε he

end SOSLift
