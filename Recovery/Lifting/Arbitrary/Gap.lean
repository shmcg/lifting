import Lifting.Arbitrary.Channel
import Lifting.Arbitrary.ChannelEnergy

/-!
Strict variance contraction of the paired observation. If two rows have
a common minority neighbor, they have a common majority neighbor too.
They can therefore lead to the same pair. Conditional variance controls
the squared difference on such rows, and connectivity propagates this
control to all pairs of rows.
-/

noncomputable section
open Finset
open scoped BigOperators
namespace Arbitrary.Gadget
variable {X Y : Type} [Fintype X] [Fintype Y] (G : Gadget X Y)

def loss (u : X → ℝ) : ℝ :=
  (𝔼 x, u x ^ 2) - (𝔼 w, G.mass w * (G.cond u w)^2)

theorem loss_eq [Regular G] (u : X → ℝ) :
    G.loss u = 𝔼 w, 𝔼 x, G.kernel x w * (u x - G.cond u w)^2 := by
  have loc (w : Y × Y) :
      (𝔼 x, G.kernel x w * (u x - G.cond u w)^2) =
      (𝔼 x, G.kernel x w * u x ^ 2) - G.mass w * (G.cond u w)^2 := by
    have he (x : X) : G.kernel x w * (u x - G.cond u w)^2 =
        G.kernel x w * u x^2 - (G.kernel x w * u x) * (2 * G.cond u w) +
        G.kernel x w * (G.cond u w)^2 := by ring
    simp only [he, expect_add_distrib, expect_sub_distrib, ← expect_mul]
    rw [← G.mass_cond u]
    unfold mass
    ring
  simp_rw [loc]
  rw [expect_sub_distrib, expect_comm]
  simp only [loss, ← expect_mul, G.kernel_mean, one_mul]

theorem loss_nonneg [Regular G] (u : X → ℝ) : 0 ≤ G.loss u := by
  rw [G.loss_eq]
  exact expect_nonneg fun w _ => expect_nonneg fun x _ =>
    mul_nonneg (G.kernel_nonneg x w) (sq_nonneg _)

private lemma edge_freq [Regular G] (b : Bool) (x : X) :
    (𝔼 y, G.edge b x y) = G.freq b := by
  have h := G.row b x
  simp only [dens, ← expect_div, div_eq_iff (G.freq_pos b).ne', one_mul] at h
  exact h

private lemma minority [Nonempty X] [Nonempty Y] : ∃ b, G.freq b ≤ 1/2 := by
  have he (x : X) (y : Y) : G.edge false x y + G.edge true x y = 1 := by
    cases h : G.g x y <;> simp [edge, h]
  have h : G.freq false + G.freq true = 1 := by
    simp only [freq, ← expect_add_distrib, he, Fintype.expect_const]
  rcases le_or_gt (G.freq false) (1/2) with hl|hl
  · exact ⟨false,hl⟩
  · exact ⟨true,by linarith⟩

private lemma common_pair [Regular G] [Nonempty Y] {b : Bool} (hb : G.freq b ≤ 1/2)
    {x z : X} {y : Y} (hx : G.g x y = b) (hz : G.g z y = b) :
    ∃ w, 0 < G.kernel x w ∧ 0 < G.kernel z w := by
  have ex : ∃ t, G.g x t ≠ b ∧ G.g z t ≠ b := by
    by_contra! h
    have gt : (𝔼 _ : Y, (1 : ℝ)) < 𝔼 t, (G.edge b x t + G.edge b z t) := by
      apply expect_lt_expect
      · intro t _
        by_cases hh : G.g x t = b
        · simp only [edge, ite_eq_left hh]; split <;> norm_num
        · simp [edge,hh,h t hh]
      · exact ⟨y,mem_univ _,by simp [edge,hx,hz]⟩
    rw [Fintype.expect_const,expect_add_distrib,G.edge_freq,G.edge_freq] at gt
    linarith
  obtain ⟨t,ht,ht'⟩ := ex
  have h₀ := G.freq_pos false
  have h₁ := G.freq_pos true
  have hn : G.g x t = !b := Bool.eq_not_of_ne ht
  have hn' : G.g z t = !b := Bool.eq_not_of_ne ht'
  cases b
  · refine ⟨(y,t), ?_, ?_⟩ <;> simp only [kernel,dens,edge,hx,hz,
      hn, hn', Bool.not_false, ite_true] <;> positivity
  · refine ⟨(t,y), ?_, ?_⟩ <;> simp only [kernel,dens,edge,hx,hz,
      hn, hn', Bool.not_true, ite_true] <;> positivity

variable [Nonempty X] [Nonempty Y] [Regular G]

private theorem all_controlled (hconn : ∀ b, Connected G b) (x z : X) :
    Dirichlet.controlled G.loss x z := by
  classical
  obtain ⟨b,hb⟩ := G.minority
  have hor (i j : X) (y : Y) (hi : G.g i y = b) (hj : G.g j y = b) :
      Dirichlet.controlled G.loss i j := by
    obtain ⟨w,ui,uj⟩ := G.common_pair hb hi hj
    exact Dirichlet.witnesses G.kernel_nonneg G.loss_eq ui uj
  let u : X → ℝ := fun j => if Dirichlet.controlled G.loss x j then 1 else 0
  let v : Y → ℝ := fun y =>
    if ∃ i, G.g i y = b ∧ Dirichlet.controlled G.loss x i then 1 else 0
  have he (j : X) (y : Y) (h : G.g j y = b) : u j = v y := by
    have hi : Dirichlet.controlled G.loss x j ↔
        ∃ i, G.g i y = b ∧ Dirichlet.controlled G.loss x i := by
      refine ⟨fun k => ⟨j,h,k⟩, ?_⟩
      rintro ⟨i,hi,k⟩
      exact Dirichlet.trans k (hor i j y hi h)
    simp only [u,v,hi]
  obtain ⟨y⟩ := ‹Nonempty Y›
  have hu := (hconn b u v he x y).trans (hconn b u v he z y).symm
  by_contra hn
  simp [u,Dirichlet.refl G.loss_nonneg,hn] at hu

/-- Uniform contraction for this fixed gadget, in squared probability L².
The constant is independent of the word length and of the tested function. -/
theorem paired_contraction (hconn : ∀ b, Connected G b) :
    ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∀ u : X → ℝ,
      (𝔼 w, G.mass w * (G.cond u w)^2) ≤ (𝔼 x, u x)^2 + k * Balanced.variance u := by
  obtain ⟨k,hk,hk',h⟩ := Dirichlet.gap G.loss_nonneg (G.all_controlled hconn)
  refine ⟨k,hk,hk',fun u => ?_⟩
  have hu := h u
  unfold Balanced.variance loss at hu
  unfold Balanced.variance
  linarith only [hu]

end Arbitrary.Gadget
