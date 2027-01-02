import Lifting.Balanced.Gap
import Lifting.Balanced.PositiveDefs

/-! Pass from paired columns to the two orientations of the positive split. -/
open Finset
open scoped BigOperators
noncomputable section
namespace Balanced.Gadget
variable {X Y : Type} [Fintype X] [Fintype Y] (G : Gadget X Y)

def av (f : Y × Y → ℝ) (w : Y × Y) := (f w + f w.swap)/2
def dif (f : Y × Y → ℝ) (w : Y × Y) := (f w - f w.swap)/2

omit [Fintype Y] in
lemma av_dom {f : Y × Y → ℝ} (h : ∀ w, 0 ≤ f w) (w : Y × Y) :
    |dif f w| ≤ av f w := by
  unfold dif av
  rw [abs_le]
  constructor <;> linarith [h w, h w.swap]

lemma swap_expect (f : Y × Y → ℝ) :
    (𝔼 w, G.mass w * f w.swap) = (𝔼 w, G.mass w * f w) := by
  apply Fintype.expect_equiv (Equiv.prodComm _ _)
  intro w
  exact congrArg (· * f w.swap) (G.mass_swap w).symm

lemma av_expect (f : Y × Y → ℝ) :
    (𝔼 w, G.mass w * av f w) = (𝔼 w, G.mass w * f w) := by
  simp only [av, ← mul_div_assoc, mul_add, ← expect_div, expect_add_distrib,
    G.swap_expect]
  ring

variable [Nonempty X] [Nonempty Y]

omit [Nonempty X] in
lemma cond_expect (u : X → ℝ) :
    (𝔼 w, G.mass w * G.cond u w) = 𝔼 x, u x := by
  simp only [G.mass_cond]
  rw [expect_comm]
  simp only [← expect_mul, G.kernel_mean, one_mul]

lemma av_energy (f : Y × Y → ℝ) {a μ : ℝ} (ha : 1 ≤ a)
    (h : (𝔼 w, G.mass w * f w) = μ) :
    (𝔼 w, G.mass w * (av f w ^ 2 + a * dif f w ^ 2)) ≤
    μ^2 + a * ((𝔼 w, G.mass w * (f w)^2) - μ^2) := by
  have H : (𝔼 w, G.mass w * (av f w ^ 2 + a * dif f w ^ 2)) ≤
      𝔼 w, (a * (G.mass w * av (fun i => f i ^ 2) w) +
        (1-a) * (2*μ*(G.mass w * av f w) - G.mass w * μ^2)) := by
    apply expect_le_expect; intro w _
    have e := mul_nonneg (G.mass_nonneg w)
      (mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (av f w - μ)))
    unfold av dif at *
    linarith only [e]
  simp only [expect_add_distrib, ← mul_expect, expect_sub_distrib, ← expect_mul,
    G.av_expect, h, G.mass_mean] at H
  linarith only [H]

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

def raw (v : Y → ℝ) (w : Y × Y) := v w.1
def selected (b : Bool) (v : Y → ℝ) (w : Y × Y) := if b then v w.2 else v w.1
omit [Nonempty X] in
lemma kernel_selected (x : X) (v : Y → ℝ) (b : Bool) :
    (𝔼 w, G.kernel x w * selected b v w) =
       𝔼 y, v y * (1 + sgn b * G.g x y) := by
  rw [eprod]
  cases b
  · have he (y z : Y) : G.kernel x (y,z) * selected false v (y,z) =
        v y * (1 + G.g x y) * (1 - G.g x z) := by simp [kernel, selected]; ring
    simp only [he, ← mul_expect, expect_sub_distrib, Fintype.expect_const, G.row,
      sub_zero, mul_one, sgn, Bool.false_eq_true, ↓reduceIte, one_mul]
  · have he (y z : Y) : G.kernel x (y,z) * selected true v (y,z) =
        (1 + G.g x y) * (v z * (1 - G.g x z)) := by simp [kernel, selected]; ring
    simp only [he, ← mul_expect, ← expect_mul, expect_add_distrib, Fintype.expect_const,
      G.row, add_zero, one_mul, sgn, ↓reduceIte, neg_one_mul, sub_eq_add_neg]

omit [Nonempty X] in
lemma orient_eq (u : X → ℝ) (v : Y → ℝ) (b : Bool) :
    (𝔼 w, G.mass w * (av (G.cond u) w * av (raw v) w +
       sgn b * dif (G.cond u) w * dif (raw v) w)) =
      𝔼 x, 𝔼 y, u x * v y * (1 + sgn b * G.g x y) := by
  have aux (w : Y × Y) : av (G.cond u) w * av (raw v) w +
       sgn b * dif (G.cond u) w * dif (raw v) w =
       av (fun w => G.cond u w * selected b v w) w := by
    cases b <;> simp [av, dif, raw, sgn, selected] <;> ring
  simp only [aux, G.av_expect, ← mul_assoc, G.mass_cond, expect_mul]
  rw [expect_comm]
  apply expect_congr rfl; intro x _
  have e := congrArg (fun t => u x * t) (G.kernel_selected x v b)
  simp only [mul_expect, ← mul_assoc] at e
  simpa only [mul_comm (u x) (G.kernel x _)] using e
end Balanced.Gadget
