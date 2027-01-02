module

public import Lifting.Balanced.Channel

@[expose] public section

/-! A quantitative strong data processing bound for the paired-column channel. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Balanced
variable {X Y : Type} [Fintype X] [Fintype Y]

def variance (u : X → ℝ) := (𝔼 x, (u x)^2) - (𝔼 x, u x)^2
def halfSq (u : X → ℝ) (x z : X) := (u x - u z)^2 / 2

lemma weighted_halfsq (u w : X → ℝ) :
    (𝔼 x, 𝔼 z, halfSq u x z * (w x * w z)) =
    (𝔼 x, w x) * (𝔼 z, w z * u z ^ 2) - (𝔼 x, w x * u x)^2 := by
  have e (x z : X) : halfSq u x z * (w x * w z) =
      ((w x * u x^2) * w z + w x * (w z * u z^2))/2 - (w x * u x) * (w z * u z) := by
    unfold halfSq
    ring
  simp only [e, expect_sub_distrib, ← expect_div, expect_add_distrib, ← mul_expect,
    ← expect_mul]
  ring

lemma mean_halfsq [Nonempty X] (u : X → ℝ) :
    (𝔼 x, 𝔼 z, halfSq u x z) = variance u := by
  simpa [variance, Fintype.expect_const] using weighted_halfsq u (fun _ => 1)

lemma variance_nonneg [Nonempty X] (u : X → ℝ) : 0 ≤ variance u := by
  rw [← mean_halfsq]
  exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => by unfold halfSq; positivity

namespace Gadget
variable (G : Gadget X Y)

def corr (x z : X) := 𝔼 y, G.g x y * G.g z y

lemma overlap [Nonempty Y] (x z : X) :
    (𝔼 w, G.kernel x w * G.kernel z w) = (1 + G.corr x z)^2 := by
  have h (u v : Y) : G.kernel x (u,v) * G.kernel z (u,v) =
      (1 + G.g x u + G.g z u + G.g x u * G.g z u) *
      (1 - G.g x v - G.g z v + G.g x v * G.g z v) := by
    simp only [kernel]
    ring
  rw [eprod]
  simp only [h, ← Fintype.expect_mul_expect, expect_add_distrib, expect_sub_distrib,
    G.row, Fintype.expect_const, add_zero, sub_zero, corr, sq]

lemma cross_moment (u : X → ℝ) :
    (𝔼 x, 𝔼 z, halfSq u x z * G.corr x z) =
    -(𝔼 y, (𝔼 x, G.g x y * u x)^2) := by
  simp only [corr, mul_expect]
  have h (x : X) : (𝔼 z, 𝔼 y, halfSq u x z * (G.g x y * G.g z y)) =
      𝔼 y, 𝔼 z, halfSq u x z * (G.g x y * G.g z y) := expect_comm _ _ _
  simp_rw [h]
  rw [expect_comm, ← expect_neg_distrib]
  refine expect_congr rfl fun y _ => ?_
  simpa only [G.col, zero_mul, zero_sub] using weighted_halfsq u (fun x => G.g x y)

def loss (u : X → ℝ) (w : Y × Y) :=
  (𝔼 x, G.kernel x w * u x^2) - G.mass w * (G.cond u w)^2

lemma weighted_loss (u : X → ℝ) (w : Y × Y) :
    (𝔼 x, 𝔼 z, halfSq u x z * (G.kernel x w * G.kernel z w)) =
      G.mass w * G.loss u w := by
  rw [weighted_halfsq u (fun x => G.kernel x w)]
  unfold loss
  rw [← G.mass_cond u w]
  unfold mass
  ring

lemma loss_nonneg (u : X → ℝ) (w : Y × Y) : 0 ≤ G.loss u w := by
  rcases (G.mass_nonneg w).eq_or_lt with h|h
  · simp [loss, h.symm, G.mass_mul_zero w h.symm]
  apply nonneg_of_mul_nonneg_right _ h
  rw [← G.weighted_loss]
  apply expect_nonneg; intro x _
  apply expect_nonneg; intro z _
  exact mul_nonneg (by unfold halfSq; positivity)
    (mul_nonneg (G.kernel_nonneg x w) (G.kernel_nonneg z w))

lemma energy [Nonempty Y] (u : X → ℝ) :
    (𝔼 w, G.loss u w) = (𝔼 x, u x^2) - 𝔼 w, G.mass w * (G.cond u w)^2 := by
  unfold loss
  rw [expect_sub_distrib, expect_comm]
  simp only [← expect_mul, G.kernel_mean, one_mul]

variable [Nonempty X] [Nonempty Y]

lemma dirichlet_upper (u : X → ℝ) :
    (𝔼 x, 𝔼 z, halfSq u x z * (1 + G.corr x z)^2) ≤
      2 * ((𝔼 x, u x^2) - 𝔼 w, G.mass w * (G.cond u w)^2) := by
  simp only [← G.overlap, mul_expect]
  have h (x : X) : (𝔼 z, 𝔼 w, halfSq u x z * (G.kernel x w * G.kernel z w)) =
       𝔼 w, 𝔼 z, halfSq u x z * (G.kernel x w * G.kernel z w) := expect_comm _ _ _
  simp_rw [h]
  rw [expect_comm, ← G.energy, mul_expect]
  apply expect_le_expect; intro w _
  rw [G.weighted_loss]
  exact mul_le_mul_of_nonneg_right (G.mass_le_two w) (G.loss_nonneg u w)
omit [Nonempty Y] in
/-- Linearizing (1+b)² by its tangent at t avoids division by the variance. -/
lemma dirichlet_lower (u : X → ℝ) (t : ℝ) :
    (2*t-t^2)*variance u - 2*t*(𝔼 y, (𝔼 x, G.g x y * u x)^2) ≤
       (𝔼 x, 𝔼 z, halfSq u x z * (1 + G.corr x z)^2) := by
  have h : (𝔼 x, 𝔼 z, ((2*t-t^2)*halfSq u x z + 2*t*(halfSq u x z * G.corr x z))) ≤
       (𝔼 x, 𝔼 z, halfSq u x z * (1 + G.corr x z)^2) := by
    apply expect_le_expect; intro x _
    apply expect_le_expect; intro z _
    have e := mul_nonneg (show 0 ≤ halfSq u x z by unfold halfSq; positivity)
      (sq_nonneg (1 + G.corr x z - t))
    linarith only [e]
  simp only [expect_add_distrib, ← mul_expect, mean_halfsq, G.cross_moment, mul_neg,
    ← sub_eq_add_neg] at h
  exact h

/-- The squared centered norm of the paired-column channel is at most
1 − (1 − ρ²)²/2, with ρ = 1/l. -/
theorem paired_contraction {l : ℝ} (hl : 1 < l) (hs : Spectral G.flip l) (u : X → ℝ) :
    (𝔼 w, G.mass w * (G.cond u w)^2) ≤
    (𝔼 x, u x)^2 + (1 - (1 - 1/l^2)^2/2)*variance u := by
  let r := 𝔼 y, (𝔼 x, G.g x y * u x)^2
  let t := 1 - 1/l^2
  have hl2 : 1 < l^2 := by nlinarith
  have ht : 0 < t := sub_pos.mpr ((div_lt_self (by norm_num) hl2))
  have h := hs u
  simp only [flip, mul_pow, ← mul_expect] at h
  have h1 : l^2*r ≤ variance u := by
    unfold r variance; linarith only [h]
  have h2 : r ≤ 1/l^2 * variance u := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith : 0 < l^2), mul_comm]
    exact h1
  have h3 : t^2 * variance u ≤ 2 * ((𝔼 x, u x^2) - 𝔼 w, G.mass w * (G.cond u w)^2) := by
    apply le_trans _ ((G.dirichlet_lower u t).trans (G.dirichlet_upper u))
    change t^2 * variance u ≤ (2*t-t^2)*variance u - 2*t*r
    have h4 := mul_le_mul_of_nonneg_left h2 ht.le
    unfold t at h4 ⊢
    linarith only [h4]
  unfold t variance at h3
  unfold variance
  linarith only [h3]
end Gadget
end Balanced
