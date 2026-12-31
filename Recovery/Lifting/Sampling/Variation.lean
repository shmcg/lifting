import Lifting.Sampling.Law

/-! On probability laws the overlap deficit is the usual total variation. -/
noncomputable section
namespace Arbitrary.Sampling
open Finset
variable {X Y : Type} [Fintype X] [Fintype Y]

private lemma min_half (x y : ℝ) : min x y = (x + y - |x - y|)/2 := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem tv_eq {p q : X → ℝ} (hp : Law p) (hq : Law q) :
    tv p q = (∑ x, |p x - q x|)/2 := by
  simp only [tv,min_half,← sum_div,sum_sub_distrib,sum_add_distrib,hp.2,hq.2]
  ring

theorem tv₂_eq {P Q : X → Y → ℝ} (hP : Law₂ P) (hQ : Law₂ Q) :
    tv₂ P Q = (∑ x, ∑ y, |P x y - Q x y|)/2 := by
  simp only [tv₂,min_half,← sum_div,sum_sub_distrib,sum_add_distrib,hP.2,hQ.2]
  ring

end Arbitrary.Sampling
