import Lifting.Balanced.Gap
import Lifting.Balanced.PositiveDefs

/-! Pass from paired columns to the two orientations of the positive split. -/
open Finset
open scoped BigOperators
noncomputable section
namespace Balanced.Gadget
variable {X Y : Type} [Fintype X] [Fintype Y]

def av (f : Y × Y → ℝ) (w : Y × Y) := (f w + f w.swap)/2
def dif (f : Y × Y → ℝ) (w : Y × Y) := (f w - f w.swap)/2

omit [Fintype Y] in
lemma av_dom {f : Y × Y → ℝ} (h : ∀ w, 0 ≤ f w) (w : Y × Y) :
    |dif f w| ≤ av f w := by
  unfold dif av
  rw [abs_le]
  constructor <;> linarith [h w, h w.swap]

def raw (v : Y → ℝ) (w : Y × Y) := v w.1
def selected (b : Bool) (v : Y → ℝ) (w : Y × Y) := if b then v w.2 else v w.1

end Balanced.Gadget

namespace Balanced.Swap
open Gadget
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {T : Type} [PairChannel T X Y] (G : T) [UniformPair G]

lemma swap_expect (f : Y × Y → ℝ) :
    (𝔼 w, pairMass G w * f w.swap) = (𝔼 w, pairMass G w * f w) := by
  apply Fintype.expect_equiv (Equiv.prodComm _ _)
  intro w
  exact congrArg (· * f w.swap) (UniformPair.swap (G := G) w).symm

lemma av_expect (f : Y × Y → ℝ) :
    (𝔼 w, pairMass G w * av f w) = (𝔼 w, pairMass G w * f w) := by
  simp only [av, ← mul_div_assoc, mul_add, ← expect_div, expect_add_distrib,
    swap_expect G]
  ring

variable [Nonempty X] [Nonempty Y]

omit [Nonempty X] in
lemma cond_expect (u : X → ℝ) :
    (𝔼 w, pairMass G w * pairCond G u w) = 𝔼 x, u x := by
  simp only [pairMass_cond G]
  rw [expect_comm]
  simp only [← expect_mul, pair_mean_one G, one_mul]

lemma av_energy (f : Y × Y → ℝ) {a μ : ℝ} (ha : 1 ≤ a)
    (h : (𝔼 w, pairMass G w * f w) = μ) :
    (𝔼 w, pairMass G w * (av f w ^ 2 + a * dif f w ^ 2)) ≤
    μ^2 + a * ((𝔼 w, pairMass G w * (f w)^2) - μ^2) := by
  have H : (𝔼 w, pairMass G w * (av f w ^ 2 + a * dif f w ^ 2)) ≤
      𝔼 w, (a * (pairMass G w * av (fun i => f i ^ 2) w) +
        (1-a) * (2*μ*(pairMass G w * av f w) - pairMass G w * μ^2)) := by
    apply expect_le_expect; intro w _
    have e := mul_nonneg (pairMass_nonneg G w)
      (mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (av f w - μ)))
    unfold av dif at *
    linarith only [e]
  simp only [expect_add_distrib, ← mul_expect, expect_sub_distrib, ← expect_mul,
    av_expect G, h, pairMass_mean G] at H
  linarith only [H]

omit [Nonempty X] in
lemma kernel_selected (x : X) (v : Y → ℝ) (b : Bool) :
    (𝔼 w, PairChannel.pair G x w * selected b v w) =
       𝔼 y, v y * PairChannel.dens G b x y := by
  rw [eprod]
  cases b
  · have he (y z : Y) : PairChannel.pair G x (y,z) * selected false v (y,z) =
        v y * PairChannel.dens G false x y * PairChannel.dens G true x z := by
      simp [PairChannel.split, selected]
      ring
    simp only [he, ← mul_expect, UniformPair.row (G := G), mul_one]
  · have he (y z : Y) : PairChannel.pair G x (y,z) * selected true v (y,z) =
        PairChannel.dens G false x y * (v z * PairChannel.dens G true x z) := by
      simp [PairChannel.split, selected]
      ring
    simp only [he, ← mul_expect, ← expect_mul, UniformPair.row (G := G), one_mul]

omit [Nonempty X] in
lemma oriented_pair (u : X → ℝ) (v : Y → ℝ) (b : Bool) :
    (𝔼 w, pairMass G w * (av (pairCond G u) w * av (raw v) w +
       sgn b * dif (pairCond G u) w * dif (raw v) w)) =
      𝔼 x, 𝔼 y, u x * v y * PairChannel.dens G b x y := by
  have aux (w : Y × Y) : av (pairCond G u) w * av (raw v) w +
       sgn b * dif (pairCond G u) w * dif (raw v) w =
       av (fun w => pairCond G u w * selected b v w) w := by
    cases b <;> simp [av, dif, raw, sgn, selected] <;> ring
  simp only [aux, av_expect G, ← mul_assoc, pairMass_cond G, expect_mul]
  rw [expect_comm]
  apply expect_congr rfl; intro x _
  have e := congrArg (fun t => u x * t) (kernel_selected G x v b)
  simp only [mul_expect, ← mul_assoc] at e
  simpa only [mul_comm (u x) (PairChannel.pair G x _)] using e
end Balanced.Swap

namespace Balanced.Gadget
variable {X Y : Type} [Fintype X] [Fintype Y] (G : Gadget X Y)

lemma swap_expect (f : Y × Y → ℝ) :
    (𝔼 w, G.mass w * f w.swap) = (𝔼 w, G.mass w * f w) :=
  Swap.swap_expect G f

lemma av_expect (f : Y × Y → ℝ) :
    (𝔼 w, G.mass w * av f w) = (𝔼 w, G.mass w * f w) :=
  Swap.av_expect G f

variable [Nonempty X] [Nonempty Y]

omit [Nonempty X] in
lemma cond_expect (u : X → ℝ) :
    (𝔼 w, G.mass w * G.cond u w) = 𝔼 x, u x :=
  Swap.cond_expect G u

lemma av_energy (f : Y × Y → ℝ) {a μ : ℝ} (ha : 1 ≤ a)
    (h : (𝔼 w, G.mass w * f w) = μ) :
    (𝔼 w, G.mass w * (av f w ^ 2 + a * dif f w ^ 2)) ≤
    μ^2 + a * ((𝔼 w, G.mass w * (f w)^2) - μ^2) :=
  Swap.av_energy G f ha h

lemma orient_energy (u : X → ℝ) {a k : ℝ} (ha : 1 ≤ a)
    (hc : (𝔼 w, G.mass w * (G.cond u w)^2) ≤ (𝔼 x, u x)^2 + k * variance u) :
    ((𝔼 w, G.mass w * (av (G.cond u) w ^ 2 + a * dif (G.cond u) w ^ 2)) +
     (𝔼 w, G.flip.mass w * (av (fun z => u z.1) w ^ 2 +
       a * dif (fun z => u z.1) w ^ 2)))/2 ≤
    (𝔼 x, u x)^2 + a * ((1+k)/2) * variance u := by
  have h := G.av_energy (G.cond u) ha (G.cond_expect u)
  have t := G.flip.av_energy (fun z => u z.1) ha (G.flip.mass_integral u)
  rw [G.flip.mass_integral (fun x => u x ^ 2)] at t
  have j := mul_le_mul_of_nonneg_left hc (show 0 ≤ a by linarith)
  unfold variance at j ⊢
  linarith only [j,h,t]

omit [Nonempty X] in
lemma kernel_selected (x : X) (v : Y → ℝ) (b : Bool) :
    (𝔼 w, G.kernel x w * selected b v w) =
       𝔼 y, v y * (1 + sgn b * G.g x y) :=
  Swap.kernel_selected G x v b

omit [Nonempty X] in
lemma orient_eq (u : X → ℝ) (v : Y → ℝ) (b : Bool) :
    (𝔼 w, G.mass w * (av (G.cond u) w * av (raw v) w +
       sgn b * dif (G.cond u) w * dif (raw v) w)) =
      𝔼 x, 𝔼 y, u x * v y * (1 + sgn b * G.g x y) :=
  Swap.oriented_pair G u v b

end Balanced.Gadget
