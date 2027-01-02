import Lifting.Strengthening.FourierMass
/-! A choice of a Boolean test inside a small event. Its values off the event
are prescribed, so the resulting test can still witness a gap in bias. -/
noncomputable section
namespace Arbitrary.Fourier
open Finset Filter
open Balanced (Word fourier sgn chi weightedMass)
open Balanced.Swap (DegreeLT)
open Balanced.Signed (tensorMean)
open scoped BigOperators
variable {n : ℕ}

variable {Ω : Type} [Fintype Ω]

private lemma real_part (T e a : Ω → ℝ) (he : ∀ x, e x = 0 ∨ e x = 1)
    (hT : ∀ x, T x = 0 ∨ T x = 1) (M : ℝ)
    (h : ∀ u : Ω → ℝ, (∀ x, u x = 0 ∨ u x = 1) →
      (∀ x, e x = 0 → u x = T x) → |𝔼 x, u x * a x| < M) :
    (𝔼 x, e x * |a x|) < 2*M := by
  let u := fun x => if e x = 0 then T x else if 0 ≤ a x then (1:ℝ) else 0
  let v := fun x => if e x = 0 then T x else if 0 ≤ a x then (0:ℝ) else 1
  have hu := h u (by intro x; unfold u; split; exact hT x; split <;> simp)
    (by intro x hx; simp [u,hx])
  have hv := h v (by intro x; unfold v; split; exact hT x; split <;> simp)
    (by intro x hx; simp [v,hx])
  have hm (x : Ω) : e x * |a x| = u x * a x - v x * a x := by
    rcases he x with h0|h1
    · simp [u,v,h0]
    · by_cases ha : 0 ≤ a x
      · simp [u,v,h1,ha,abs_of_nonneg ha]
      · simp [u,v,h1,ha,abs_of_neg (lt_of_not_ge ha)]
  simp only [hm,expect_sub_distrib]
  linarith [(abs_lt.mp hu).2, (abs_lt.mp hv).1]

lemma select (T e : Ω → ℝ) (W : Ω → ℂ)
    (he : ∀ x, e x = 0 ∨ e x = 1) (hT : ∀ x, T x = 0 ∨ T x = 1) :
    ∃ u : Ω → ℝ, (∀ x, u x = 0 ∨ u x = 1) ∧ (∀ x, e x = 0 → u x = T x) ∧
      (𝔼 x, e x * ‖W x‖) ≤ 4 * ‖𝔼 x, (u x : ℂ) * W x‖ := by
  by_contra! h
  let M := (𝔼 x, e x * ‖W x‖) / 4
  have H (u : Ω → ℝ) (hu : ∀ x, u x = 0 ∨ u x = 1)
      (h0 : ∀ x, e x = 0 → u x = T x) : ‖𝔼 x, (u x : ℂ) * W x‖ < M := by
    unfold M
    linarith [h u hu h0]
  have hr := real_part T e (fun x => (W x).re) he hT M (by
    intro u hu h0
    simpa [Complex.re_expect,Complex.mul_re] using
      lt_of_le_of_lt (Complex.abs_re_le_norm _) (H u hu h0))
  have hi := real_part T e (fun x => (W x).im) he hT M (by
    intro u hu h0
    simpa [Complex.im_expect,Complex.mul_im] using
      lt_of_le_of_lt (Complex.abs_im_le_norm _) (H u hu h0))
  have hl : (𝔼 x, e x * ‖W x‖) ≤ 𝔼 x, e x * (|(W x).re| + |(W x).im|) :=
    expect_le_expect fun x _ => mul_le_mul_of_nonneg_left
      (Complex.norm_le_abs_re_add_abs_im _) (by rcases he x with h'|h' <;> simp [h'])
  simp only [mul_add,expect_add_distrib] at hl
  unfold M at hr hi
  linarith

end Arbitrary.Fourier
