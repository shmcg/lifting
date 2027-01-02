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

namespace Swap

/-- In the two-column experiment the first column has color false and
the second has color true. The two colors need not have equal frequency. -/
class PairChannel (T : Type) (X Y : outParam Type) where
  dens : T → Bool → X → Y → ℝ
  pair : T → X → Y × Y → ℝ
  nn : ∀ G x w, 0 ≤ pair G x w
  split : ∀ G x w, pair G x w = dens G false x w.1 * dens G true x w.2

open PairChannel
variable {T : Type} [PairChannel T X Y]

def pairMass (G : T) (w : Y × Y) : ℝ := 𝔼 x, pair G x w

/-- Only the marginal and transfer identities need regularity. -/
class UniformPair (G : T) : Prop where
  swap : ∀ w, pairMass G w.swap = pairMass G w
  row : ∀ [Nonempty Y] b x, (𝔼 y, dens G b x y) = 1
  col : ∀ [Nonempty X] b y, (𝔼 x, dens G b x y) = 1

variable (G : T)

omit [Fintype Y] in
theorem pairMass_nonneg (w : Y × Y) : 0 ≤ pairMass G w :=
  expect_nonneg fun x _ => PairChannel.nn G x w

omit [Fintype Y] in
theorem pair_zero (w : Y × Y) (hm : pairMass G w = 0) (x : X) :
    pair G x w = 0 :=
  (expect_eq_zero_iff_of_nonneg (fun i _ => PairChannel.nn G i w)).mp hm x (mem_univ x)

def pairCond (u : X → ℝ) (w : Y × Y) : ℝ := (𝔼 x, pair G x w * u x) / pairMass G w

omit [Fintype Y] in
theorem pairMass_cond (u : X → ℝ) (w : Y × Y) :
    pairMass G w * pairCond G u w = 𝔼 x, pair G x w * u x := by
  by_cases h : pairMass G w = 0
  · simp [h, pair_zero G w h]
  exact mul_div_cancel₀ _ h

variable [UniformPair G] [Nonempty Y]

theorem pair_mean_one (x : X) : (𝔼 w, pair G x w) = 1 := by
  rw [eprod]
  simp only [PairChannel.split, ← mul_expect, UniformPair.row (G := G), mul_one]

theorem pairMass_mean [Nonempty X] : (𝔼 w, pairMass G w) = 1 := by
  unfold pairMass
  rw [expect_comm]
  simp only [pair_mean_one G, Fintype.expect_const]

end Swap

namespace Gadget
variable (G : Gadget X Y)

theorem kernel_nonneg (x : X) (w : Y × Y) : 0 ≤ G.kernel x w := by
  unfold kernel
  rcases G.sign x w.1 with h|h <;> rcases G.sign x w.2 with k|k <;> norm_num [h,k]

instance : Swap.PairChannel (Gadget X Y) X Y where
  dens G b x y := 1 + sgn b * G.g x y
  pair := Gadget.kernel
  nn := Gadget.kernel_nonneg
  split G x w := by simp [Gadget.kernel, sgn, sub_eq_add_neg]

theorem mass_nonneg (w : Y × Y) : 0 ≤ G.mass w :=
  Swap.pairMass_nonneg G w

theorem mass_swap (w : Y × Y) : G.mass w.swap = G.mass w := by
  have he : ∀ x, G.kernel x w.swap = G.kernel x w + 2 * G.g x w.2 - 2 * G.g x w.1 := by
    intro x
    simp only [kernel, Prod.fst_swap, Prod.snd_swap]
    ring
  simp only [mass, he, expect_sub_distrib, expect_add_distrib, ← mul_expect, G.col,
    mul_zero, add_zero, sub_zero]

theorem mass_mul_zero (w : Y × Y) (hm : G.mass w = 0) (x : X) :
    G.kernel x w = 0 :=
  Swap.pair_zero G w hm x

def cond (u : X → ℝ) (w : Y × Y) : ℝ := (𝔼 x, G.kernel x w * u x) / G.mass w

theorem cond_nonneg {u : X → ℝ} (hu : ∀ x, 0 ≤ u x) (w : Y × Y) :
    0 ≤ G.cond u w :=
  div_nonneg (expect_nonneg fun i _ => mul_nonneg (G.kernel_nonneg i w) (hu i))
    (G.mass_nonneg w)

theorem mass_cond (u : X → ℝ) (w : Y × Y) :
    G.mass w * G.cond u w = 𝔼 x, G.kernel x w * u x :=
  Swap.pairMass_cond G u w

instance (G : Gadget X Y) : Swap.UniformPair G where
  swap := G.mass_swap
  row b x := by
    change (𝔼 y, (1 + sgn b * G.g x y)) = 1
    simp [expect_add_distrib, ← mul_expect, G.row]
  col b y := by
    change (𝔼 x, (1 + sgn b * G.g x y)) = 1
    simp [expect_add_distrib, ← mul_expect, G.col]

theorem kernel_mean [Nonempty Y] (x : X) : (𝔼 w, G.kernel x w) = 1 :=
  Swap.pair_mean_one G x

theorem mass_mean [Nonempty X] [Nonempty Y] : (𝔼 w, G.mass w) = 1 :=
  Swap.pairMass_mean G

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
