import Lifting.Arbitrary.Expansion
import Lifting.Arbitrary.Fiber

/-! Unnormalized internal information in nats for one transcript likelihood. -/
noncomputable section
namespace Pointwise
open Balanced (Word)
open Balanced.Positive Arbitrary Real Finset
open scoped BigOperators
variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

def rowMass (G : Gadget X Y) (z : Word n)
    (M : (Fin n → X) → (Fin n → Y) → ℝ) (x : Fin n → X) : ℝ :=
  𝔼 y, M x y * ∏ i, G.dens (z i) (x i) (y i)

def colMass (G : Gadget X Y) (z : Word n)
    (M : (Fin n → X) → (Fin n → Y) → ℝ) (y : Fin n → Y) : ℝ :=
  𝔼 x, M x y * ∏ i, G.dens (z i) (x i) (y i)

def internal (G : Gadget X Y) (z : Word n)
    (M : (Fin n → X) → (Fin n → Y) → ℝ) : ℝ :=
  2 * profile G (fun x y => M x y * log (M x y)) z -
    (𝔼 x, rowMass G z M x * log (rowMass G z M x)) -
    (𝔼 y, colMass G z M y * log (colMass G z M y))

def HasMeanWidth (G : Gadget X Y) (γ : ℝ) : Prop :=
  ∀ {n : ℕ} (z : Word n) (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ),
    (∀ x, 0 ≤ u x) → (∀ y, 0 ≤ v y) →
      ∃ c : Pattern n → ℝ, (∀ s, 0 ≤ c s) ∧
        (∀ w, profile G (fun x y => u x * v y) w = ∑ s, c s * cube s w) ∧
        2 * log γ * (∑ s, (width s : ℝ) * (c s * cube s z)) ≤
          internal G z (fun x y => u x * v y)

end Pointwise
