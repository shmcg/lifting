import Lifting.Balanced.SOS

/-! Finite nonnegative weighted sums of squares, charged for the
squared Fourier ℓ₁ norm of each root. The degree bound is strict. -/
noncomputable section
namespace Arbitrary.Sparse
open Finset
open Balanced (Word fourier)
open Balanced.Swap (DegreeLT)

def Budget {n : ℕ} (d : ℕ) (q : Word n → ℝ) (b : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a : J → ℝ) (p : J → Word n → ℝ),
    (∀ i, 0 ≤ a i) ∧ (∀ i, DegreeLT d (p i)) ∧
    (∀ z, q z = ∑ i, a i * (p i z)^2) ∧
    (∑ i, a i * (∑ s, |fourier (p i) s|)^2) ≤ b

end Arbitrary.Sparse
