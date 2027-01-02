module

public import Lifting.Balanced.PositiveDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators
namespace Balanced.Positive

variable {X Y : Type} [Fintype X] [Fintype Y]
def lit (a : Option Bool) (b : Bool) : ℝ :=
  if a = none ∨ a = some b then 1 else 0
def width1 (a : Option Bool) : ℕ := if a = none then 0 else 1
theorem lit_nn (a : Option Bool) (b : Bool) : 0 ≤ lit a b := by unfold lit; split <;> simp

def normp (p : ℝ) {α : Type} [Fintype α] (u : α → ℝ) : ℝ :=
  (𝔼 x, |u x| ^ p) ^ (1/p)

def whole (p : ℝ) {α : Type} [Fintype α] (u : α → X → ℝ) : ℝ :=
  (𝔼 x, 𝔼 i, |u x i| ^ p) ^ (1/p)

/-- A common list of literals for the two output bits. The cost functions
can be norms on arbitrary finite sets or budgets for suffix words. -/
structure LiteralSplit {α β : Type} (γ : ℝ) (N : (α → ℝ) → ℝ) (M : (β → ℝ) → ℝ)
    (F : Bool → α → β → ℝ) (C : ℝ) where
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
    F b x y = ∑ j, (w j * lit (a j) b) * (A j x * B j y)
  cost : ∀ b, letI := fin
    ∑ j, (γ ^ width1 (a j) * (w j * lit (a j) b)) * (N (A j) * M (B j)) ≤ C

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
        (𝔼 i, 𝔼 j, u x i * v y j * (1 + sgn b * G.g i j)) =
        ∑ j, (w j * lit (a j) b) * (A j x * B j y)
  cost : ∀ b, letI := fin
        ∑ j, (γ ^ width1 (a j) * (w j * lit (a j) b)) * (normp p (A j) * normp p (B j))
            ≤ whole p u * whole p v

def Step (G : Gadget X Y) (γ p : ℝ) : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (u : α → X → ℝ) (v : β → Y → ℝ),
    (∀ x i, 0 ≤ u x i) → (∀ y j, 0 ≤ v y j) → Nonempty (Split G γ p u v)
end Balanced.Positive
