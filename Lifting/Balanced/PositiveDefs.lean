module

public import Lifting.Balanced.Basic

@[expose] public section

/-! A representation of the two fibres by opposite scalar biases,
    with a uniform contraction for each side. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Balanced.Positive

variable {X Y Ω : Type} [Fintype X] [Fintype Y] [Fintype Ω]

structure Side (X Ω : Type) [Fintype X] [Fintype Ω] (w : Ω → ℝ) (κ : ℝ) where
  m : Ω → (X → ℝ) → ℝ
  d : Ω → (X → ℝ) → ℝ
  dom : ∀ i u, (∀ x, 0 ≤ u x) → |d i u| ≤ m i u
  energy : ∀ (u : X → ℝ) (a : ℝ), (∀ x, 0 ≤ u x) → 1 ≤ a →
    (∑ i, w i * ((m i u)^2 + a * (d i u)^2)) ≤
      (𝔼 x, u x)^2 + a * κ * ((𝔼 x, (u x)^2) - (𝔼 x, u x)^2)

structure Pairing (G : Gadget X Y) (Ω : Type) [Fintype Ω] (κ : ℝ) where
  w : Ω → ℝ
  nn : ∀ i, 0 ≤ w i
  A : Side X Ω w κ
  B : Side Y Ω w κ
  eq : ∀ (u : X → ℝ) (v : Y → ℝ) (b : Bool),
    (𝔼 x, 𝔼 y, u x * v y * (1 + sgn b * G.g x y)) =
      ∑ i, w i * (A.m i u * B.m i v + sgn b * A.d i u * B.d i v)

end Balanced.Positive
