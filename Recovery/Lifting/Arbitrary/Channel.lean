import Lifting.Arbitrary.Basic

/-! The observed pair has a positive and a negative column, sampled
independently given the row. Its marginal law is invariant under swapping,
even when the two colors have unequal frequencies. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Arbitrary.Gadget
variable {X Y : Type} [Fintype X] [Fintype Y] (G : Gadget X Y)

theorem kernel_nonneg (x : X) (w : Y × Y) : 0 ≤ G.kernel x w :=
  mul_nonneg (G.dens_nonneg false x w.1) (G.dens_nonneg true x w.2)

theorem mass_nonneg (w : Y × Y) : 0 ≤ G.mass w :=
  expect_nonneg fun i _ => G.kernel_nonneg i w

theorem mass_mul_zero (w : Y × Y) (hm : G.mass w = 0) (x : X) :
    G.kernel x w = 0 :=
  (expect_eq_zero_iff_of_nonneg (fun i _ => G.kernel_nonneg i w)).mp hm x (mem_univ x)

def cond (u : X → ℝ) (w : Y × Y) : ℝ := (𝔼 x, G.kernel x w * u x) / G.mass w

theorem cond_nonneg {u : X → ℝ} (hu : ∀ x, 0 ≤ u x) (w : Y × Y) :
    0 ≤ G.cond u w :=
  div_nonneg (expect_nonneg fun i _ => mul_nonneg (G.kernel_nonneg i w) (hu i))
    (G.mass_nonneg w)

theorem mass_cond (u : X → ℝ) (w : Y × Y) :
    G.mass w * G.cond u w = 𝔼 x, G.kernel x w * u x := by
  by_cases h : G.mass w = 0
  · simp [h, G.mass_mul_zero w h]
  exact mul_div_cancel₀ _ h

variable [Regular G]

theorem mass_swap (w : Y × Y) : G.mass w.swap = G.mass w := by
  have he (x : X) : G.kernel x w.swap = G.kernel x w +
      (G.dens false x w.2 - G.dens false x w.1) / G.freq true := by
    cases h : G.g x w.1 <;> cases k : G.g x w.2 <;>
      simp [kernel, dens, edge, h, k] <;> ring
  simp only [mass, he, expect_add_distrib, ← expect_div, expect_sub_distrib,
    G.col, sub_self, zero_div, add_zero]

theorem kernel_mean (x : X) : (𝔼 w, G.kernel x w) = 1 := by
  rw [Balanced.eprod]
  simp only [kernel, ← mul_expect, G.row, mul_one]

theorem mass_mean [Nonempty X] : (𝔼 w, G.mass w) = 1 := by
  unfold mass
  rw [expect_comm]
  simp only [G.kernel_mean, Fintype.expect_const]

theorem mass_integral (f : Y → ℝ) :
    (𝔼 w : Y × Y, G.mass w * f w.1) = 𝔼 y, f y := by
  rw [Balanced.eprod]
  have hm (y : Y) : (𝔼 z, G.mass (y,z)) = 1 := by
    unfold mass
    rw [expect_comm]
    simp only [kernel, ← mul_expect, G.row, mul_one, G.col]
  simp only [← expect_mul, hm, one_mul]

end Arbitrary.Gadget
