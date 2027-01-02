module

public import Lifting.Balanced.Basic

@[expose] public section

/-! The auxiliary observation is an ordered pair of opposite columns.
Weights are densities relative to the uniform law, including on pairs. -/

noncomputable section
open Finset
open scoped BigOperators
namespace Balanced
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem eprod (f : X × Y → ℝ) :
    (𝔼 w, f w) = 𝔼 x, 𝔼 y, f (x,y) := by
  simpa only [univ_product_univ] using expect_product univ univ f

namespace Gadget
variable (G : Gadget X Y)

theorem kernel_nonneg (x : X) (w : Y × Y) : 0 ≤ G.kernel x w := by
  unfold kernel
  rcases G.sign x w.1 with h|h <;> rcases G.sign x w.2 with k|k <;> norm_num [h,k]

theorem mass_nonneg (w : Y × Y) : 0 ≤ G.mass w :=
  expect_nonneg fun i _ => G.kernel_nonneg i w

theorem mass_swap (w : Y × Y) : G.mass w.swap = G.mass w := by
  have he : ∀ x, G.kernel x w.swap = G.kernel x w + 2 * G.g x w.2 - 2 * G.g x w.1 := by
    intro x
    simp only [kernel, Prod.fst_swap, Prod.snd_swap]
    ring
  simp only [mass, he, expect_sub_distrib, expect_add_distrib, ← mul_expect, G.col,
    mul_zero, add_zero, sub_zero]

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

theorem kernel_mean [Nonempty Y] (x : X) : (𝔼 w, G.kernel x w) = 1 := by
  rw [eprod]
  simp only [kernel, ← mul_expect, expect_sub_distrib, expect_add_distrib,
    G.row, Fintype.expect_const, sub_zero, mul_one, add_zero]

theorem mass_mean [Nonempty X] [Nonempty Y] : (𝔼 w, G.mass w) = 1 := by
  unfold mass
  rw [expect_comm]
  simp only [G.kernel_mean, Fintype.expect_const]

theorem mass_le_two [Nonempty X] (w : Y × Y) : G.mass w ≤ 2 := by
  calc
    _ ≤ 𝔼 x, 2 * (1 + G.g x w.1) := by
      apply expect_le_expect
      intro x _
      rcases G.sign x w.1 with h|h <;> rcases G.sign x w.2 with k|k <;>
        norm_num [kernel,h,k]
    _ = 2 := by rw [← mul_expect, expect_add_distrib, G.col, Fintype.expect_const]; norm_num

theorem mass_integral [Nonempty X] [Nonempty Y] (f : Y → ℝ) :
    (𝔼 w : Y × Y, G.mass w * f w.1) = 𝔼 y, f y := by
  rw [eprod]
  have hm (y : Y) : (𝔼 z, G.mass (y,z)) = 1 := by
    unfold mass
    rw [expect_comm]
    simp only [kernel, ← mul_expect, expect_sub_distrib, G.row, Fintype.expect_const,
      sub_zero, mul_one, expect_add_distrib, G.col, add_zero]
  simp only [← expect_mul, hm, one_mul]

end Gadget
end Balanced
