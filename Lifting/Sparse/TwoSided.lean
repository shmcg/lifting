import Lifting.Sparse.Smoothing
import Lifting.Sparse.Fiber

/-!
# Two-sided Gram approximation

Both conditional expectations live on the same latent product space.
The constants are uniform in the word length, matrix size and degree.
-/
noncomputable section
namespace Arbitrary.Sparse
open Finset Matrix
open scoped MatrixOrder
open Balanced.Swap (Mat DegreeLT frobSq frob_mul)

variable {X Y : Type} [Fintype X] [Fintype Y]
variable (G : Gadget X Y) {n r : ℕ}

/-- The error and the fourth moment refer to a single polynomial frame.
The bound `DegreeLT (d+1)` means degree at most `d`. -/
def Frame (d : ℕ) (K k : ℝ) (S : (Fin n → Latent X Y) → Mat (Fin r)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (F : (Fin n → Latent X Y) → Matrix J (Fin r) ℝ),
    (∀ i j, DegreeLT (d+1) (fun w => F w i j)) ∧
    (∑ w, mass G w * frobSq (S w - (F w)ᴴ * F w)) ≤ (K * Real.exp (-k*d))^2 ∧
    (∑ w, mass G w * frobSq (F w)^2) ≤ 8 + K^2

private lemma enlarge {K k C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hK : C ≤ K) (hk : k ≤ c) (d : ℕ) :
    (C * Real.exp (-c * ↑(d+1 : ℕ)))^2 ≤ (K * Real.exp (-k*d))^2 := by
  apply pow_le_pow_left₀ (by positivity)
  refine mul_le_mul hK (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (hC.le.trans hK)
  push_cast
  linarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg d : (0:ℝ) ≤ _)]

lemma frame_energy {J : Type} [Fintype J] {D : ℝ}
    (F : (Fin n → Latent X Y) → Matrix J (Fin r) ℝ)
    (hF : (∑ w, mass G w * frobSq (F w)^2) ≤ D) (hD : 0 ≤ D) :
    (∑ w, mass G w * frobSq ((F w)ᴴ * F w)) ≤ (Real.sqrt D)^2 := by
  rw [Real.sq_sqrt hD]
  refine le_trans (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (mass_nn G w)) hF
  rw [sq]
  exact frob_mul _ _

variable [Regular G] [Nonempty X] [Nonempty Y]

/-- A common law, with a low-degree approximation on each side. -/
theorem two_sided_smoothing (hc : ∀ b, Connected G b) :
    ∃ K k : ℝ, 0 < K ∧ 0 < k ∧
    ∀ {n r : ℕ} (d : ℕ)
      (A : (Fin n → X) → Mat (Fin r)) (B : (Fin n → Y) → Mat (Fin r)),
      (∀ x, (A x).PosSemidef) → (∀ y, (B y).PosSemidef) →
      (∀ x, (A x).trace ≤ 1) → (∀ y, (B y).trace ≤ 1) →
      Frame G d K k (smooth (postX G) A) ∧ Frame G d K k (smooth (postY G) B) := by
  obtain ⟨C,c,hC,hc₁,hX⟩ := @SmoothLift.smoothing_fourth (systemX G hc)
  obtain ⟨D,e,hD,he,hY⟩ := @SmoothLift.smoothing_fourth (systemY G hc)
  refine ⟨max C D, min c e, hC.trans_le (le_max_left _ _), lt_min hc₁ he, ?_⟩
  intro n r d A B hA hB htA htB
  constructor
  · obtain ⟨J,inst,F,hF,h₂,h₄⟩ := hX n r (d+1) A hA htA
    exact ⟨J,inst,F,hF,h₂.trans (enlarge hC hc₁ (le_max_left _ _) (min_le_left _ _) d),
      h₄.trans (add_le_add le_rfl (pow_le_pow_left₀ hC.le (le_max_left _ _) 2))⟩
  · obtain ⟨J,inst,H,hH,h₂,h₄⟩ := hY n r (d+1) B hB htB
    exact ⟨J,inst,H,hH,h₂.trans (enlarge hD he (le_max_right _ _) (min_le_right _ _) d),
      h₄.trans (add_le_add le_rfl (pow_le_pow_left₀ hD.le (le_max_right _ _) 2))⟩

lemma second_energy (B : (Fin n → Y) → Mat (Fin r))
    (hp : ∀ y, (B y).PosSemidef) (ht : ∀ y, (B y).trace ≤ 1) :
    (∑ w, mass G w * frobSq (smooth (postY G) B w)) ≤ (1:ℝ)^2 := by
  rw [one_pow]
  refine (sum_le_sum fun w _ => mul_le_of_le_one_right (mass_nn G w) ?_).trans
    (mass_total G (n := n)).le
  exact smooth_energy _ (postY_nn G) (postY_sum G) B hp ht w

end Arbitrary.Sparse
