module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators
namespace Balanced
variable {X Y : Type} [Fintype X] [Fintype Y]
structure Gadget (X Y : Type) [Fintype X] [Fintype Y] where
  g : X → Y → ℝ
  sign : ∀ x y, g x y = 1 ∨ g x y = -1
  row : ∀ x, (𝔼 y, g x y) = 0
  col : ∀ y, (𝔼 x, g x y) = 0
def Spectral (G : Gadget X Y) (l : ℝ) : Prop :=
  ∀ v : Y → ℝ, (𝔼 y, v y)^2 + (𝔼 x, (l * (𝔼 y, G.g x y * v y))^2) ≤ 𝔼 y, (v y)^2
abbrev Word (n : ℕ) := Fin n → Bool
def sgn (b : Bool) : ℝ := if b then -1 else 1
def chi {n : ℕ} (s : Finset (Fin n)) (z : Word n) : ℝ := ∏ i ∈ s, sgn (z i)
def fourier {n : ℕ} (f : Word n → ℝ) (s : Finset (Fin n)) : ℝ := 𝔼 z, f z * chi s z
def profile (G : Gadget X Y) {n : ℕ}
    (M : (Fin n → X) → (Fin n → Y) → ℝ) (z : Word n) : ℝ :=
  𝔼 x, 𝔼 y, M x y * ∏ i, (1 + sgn (z i) * G.g (x i) (y i))
namespace Gadget
def kernel (G : Gadget X Y) (x : X) (w : Y × Y) : ℝ :=
  (1 + G.g x w.1) * (1 - G.g x w.2)
def mass (G : Gadget X Y) (w : Y × Y) : ℝ := 𝔼 x, G.kernel x w
def flip (G : Gadget X Y) : Gadget Y X := ⟨fun y x => G.g x y, fun y x => G.sign x y, G.col, G.row⟩
end Gadget
end Balanced
