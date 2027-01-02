import Lifting.Arbitrary.Gap
import Lifting.Balanced.Orientation
import Lifting.Arbitrary.PositiveDefs

/-! Pass from paired columns to the two orientations of the positive split. -/
open Finset
open Balanced (sgn variance eprod)
open scoped BigOperators
noncomputable section
namespace Arbitrary.Gadget
variable {X Y : Type} [Fintype X] [Fintype Y] (G : Gadget X Y)

export Balanced.Gadget (av dif av_dom raw selected)

variable [Regular G]

lemma swap_expect (f : Y × Y → ℝ) :
    (𝔼 w, G.mass w * f w.swap) = (𝔼 w, G.mass w * f w) :=
  Balanced.Swap.swap_expect G f

lemma av_expect (f : Y × Y → ℝ) :
    (𝔼 w, G.mass w * av f w) = (𝔼 w, G.mass w * f w) :=
  Balanced.Swap.av_expect G f

omit [Fintype X] [Fintype Y] [Regular G] in
private lemma right_nonempty (G : Gadget X Y) : Nonempty Y := by
  obtain ⟨_,y,_⟩ := G.onto false
  exact ⟨y⟩

lemma cond_expect (u : X → ℝ) :
    (𝔼 w, G.mass w * G.cond u w) = 𝔼 x, u x := by
  have := right_nonempty G
  exact Balanced.Swap.cond_expect G u

lemma av_energy [Nonempty X] (f : Y × Y → ℝ) {a μ : ℝ} (ha : 1 ≤ a)
    (h : (𝔼 w, G.mass w * f w) = μ) :
    (𝔼 w, G.mass w * (av f w ^ 2 + a * dif f w ^ 2)) ≤
    μ^2 + a * ((𝔼 w, G.mass w * (f w)^2) - μ^2) := by
  have := right_nonempty G
  exact Balanced.Swap.av_energy G f ha h

lemma kernel_selected (x : X) (v : Y → ℝ) (b : Bool) :
    (𝔼 w, G.kernel x w * selected b v w) =
       𝔼 y, v y * G.dens b x y := by
  have := right_nonempty G
  exact Balanced.Swap.kernel_selected G x v b

lemma orient_eq (u : X → ℝ) (v : Y → ℝ) (b : Bool) :
    (𝔼 w, G.mass w * (av (G.cond u) w * av (raw v) w +
       sgn b * dif (G.cond u) w * dif (raw v) w)) =
      𝔼 x, 𝔼 y, u x * v y * G.dens b x y := by
  have := right_nonempty G
  exact Balanced.Swap.oriented_pair G u v b

lemma orient_energy [Nonempty X] [Nonempty Y] (u : X → ℝ) {a k : ℝ} (ha : 1 ≤ a)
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

end Arbitrary.Gadget
