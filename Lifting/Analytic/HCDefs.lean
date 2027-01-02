import Lifting.Arbitrary.NecLaw
import Lifting.Arbitrary.Expansion

/-! One-letter diagonal hypercontractivity and exact positive expansion costs. -/
noncomputable section
namespace BaseLimit
open Finset Real Arbitrary Arbitrary.Nec Balanced.Positive
open scoped BigOperators
variable {X Y : Type} [Fintype X] [Fintype Y]

def HC (G : Gadget X Y) (q : ℝ) : Prop :=
  ∀ (s : Bool) (u : X → ℝ) (v : Y → ℝ),
    (∀ x, 0 ≤ u x) → (∀ y, 0 ≤ v y) →
    (𝔼 x, 𝔼 y, u x * v y * G.dens s x y) ≤ normp q u * normp q v

def threshold (G : Gadget X Y) : ℝ :=
  sInf {q : ℝ | 1 ≤ q ∧ q ≤ 2 ∧ HC G q}

def Indicators (G : Gadget X Y) (γ p C : ℝ) : Prop :=
  ∀ (n : ℕ) (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ),
    (∀ x, u x = 0 ∨ u x = 1) → (∀ y, v y = 0 ∨ v y = 1) →
    Nonempty (Expansion γ (C * (normp p u * normp p v)) (profile G (fun x y => u x * v y)))

def Factors (G : Gadget X Y) (γ p C : ℝ) : Prop :=
  ∀ (n : ℕ) (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ),
    (∀ x, 0 ≤ u x) → (∀ y, 0 ≤ v y) →
    Nonempty (Expansion γ (C * (normp p u * normp p v)) (profile G (fun x y => u x * v y)))

end BaseLimit
