import Lifting.Arbitrary.SOSChannel

/-!
# Finite laws and their lift through a gadget

The overlap formula for total variation also measures how much of a
target law is lost when comparing it with a subprobability distribution.
-/
noncomputable section
namespace Arbitrary.Sampling
open Finset
open Balanced (Word)
open Gadget (unif)
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

def Law (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1

def Law₂ (P : X → Y → ℝ) : Prop := (∀ x y, 0 ≤ P x y) ∧ (∑ x, ∑ y, P x y) = 1

def tv (p q : X → ℝ) : ℝ := 1 - ∑ x, min (p x) (q x)

def tv₂ (P Q : X → Y → ℝ) : ℝ := 1 - ∑ x, ∑ y, min (P x y) (Q x y)

def UniformMarginals (P : X → Y → ℝ) : Prop :=
  (∀ x, (∑ y, P x y) = unif X) ∧ (∀ y, (∑ x, P x y) = unif Y)

variable (G : Gadget X Y)

def base (z : Word n) : ℝ := ∏ i, G.freq (z i)

def lift (p : Word n → ℝ) (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  unif (Fin n → X) * unif (Fin n → Y) *
    (p (fun i => G.g (x i) (y i)) / base G (fun i => G.g (x i) (y i)))

def push (P : (Fin n → X) → (Fin n → Y) → ℝ) (z : Word n) : ℝ :=
  ∑ x, ∑ y, if (fun i => G.g (x i) (y i)) = z then P x y else 0

end Arbitrary.Sampling
