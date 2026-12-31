import Lifting.Arbitrary.Basic
import Lifting.Balanced.SOSConverse

/-! The common test only asks for one uniform approximation degree
at fixed error for profiles of indicator rectangles. -/
noncomputable section
namespace Arbitrary
open Finset
open Balanced (Word fourier chi sgn)
open Balanced.Swap (DegreeLT inversion)

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

def Low (G : Gadget X Y) : Prop :=
  ∃ d : ℕ, ∀ (n : ℕ) (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ),
    (∀ x, u x = 0 ∨ u x = 1) → (∀ y, v y = 0 ∨ v y = 1) →
    ∃ q, DegreeLT d q ∧ ∀ z, |profile G (fun x y => u x * v y) z - q z| ≤ 1/64

lemma chi_abs (s : Finset (Fin n)) (z : Word n) : |chi s z| = 1 := by
  rw [chi, abs_prod]
  apply prod_eq_one
  intro i _
  cases z i <;> norm_num [sgn]

lemma abs_le_fourier (f : Word n → ℝ) (z : Word n) : |f z| ≤ ∑ s, |fourier f s| := by
  rw [← inversion f z]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, chi_abs, mul_one, le_refl]

end Arbitrary
