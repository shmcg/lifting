import Lifting.Arbitrary.Basic
import Lifting.Balanced.PositiveStep

/-! A representation of the two fibres by opposite scalar biases,
    with a uniform contraction for each side. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Arbitrary.Positive
open Balanced (sgn)
open Balanced.Positive (lit width1 normp whole)

variable {X Y Ω : Type} [Fintype X] [Fintype Y] [Fintype Ω]

structure Side (X Ω : Type) [Fintype X] [Fintype Ω] (w : Ω → ℝ) (κ : ℝ) where
  m : Ω → (X → ℝ) → ℝ
  d : Ω → (X → ℝ) → ℝ
  dom : ∀ i u, (∀ x, 0 ≤ u x) → |d i u| ≤ m i u
  energy : ∀ (u : X → ℝ) (a : ℝ), 1 ≤ a →
    (∑ i, w i * ((m i u)^2 + a * (d i u)^2)) ≤
      (𝔼 x, u x)^2 + a * κ * ((𝔼 x, (u x)^2) - (𝔼 x, u x)^2)

structure Pairing (G : Gadget X Y) (Ω : Type) [Fintype Ω] (κ : ℝ) where
  w : Ω → ℝ
  nn : ∀ i, 0 ≤ w i
  A : Side X Ω w κ
  B : Side Y Ω w κ
  eq : ∀ (u : X → ℝ) (v : Y → ℝ) (b : Bool),
    (𝔼 x, 𝔼 y, u x * v y * G.dens b x y) =
      ∑ i, w i * (A.m i u * B.m i v + sgn b * A.d i u * B.d i v)

structure Split (G : Gadget X Y) (γ p : ℝ) {α β : Type} [Fintype α] [Fintype β]
    (u : α → X → ℝ) (v : β → Y → ℝ) where
  I : Type
  fin : Fintype I
  a : I → Option Bool
  w : I → ℝ
  A : I → α → ℝ
  B : I → β → ℝ
  hw : ∀ j, 0 ≤ w j
  hA : ∀ j x, 0 ≤ A j x
  hB : ∀ j y, 0 ≤ B j y
  eq : ∀ b x y, letI := fin
        (𝔼 i, 𝔼 j, u x i * v y j * G.dens b i j) =
        ∑ j, (w j * lit (a j) b) * (A j x * B j y)
  cost : ∀ b, letI := fin
        ∑ j, (γ ^ width1 (a j) * (w j * lit (a j) b)) * (normp p (A j) * normp p (B j))
            ≤ whole p u * whole p v

def Step (G : Gadget X Y) (γ p : ℝ) : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (u : α → X → ℝ) (v : β → Y → ℝ),
    (∀ x i, 0 ≤ u x i) → (∀ y j, 0 ≤ v y j) → Nonempty (Split G γ p u v)
end Arbitrary.Positive
