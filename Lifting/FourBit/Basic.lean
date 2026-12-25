module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FinCases

/-! # Finite probability laws and the uniform Lp norm -/

@[expose] public section
noncomputable section
namespace FourBit.Positive
open Finset
variable {α : Type} [Fintype α]

def p : ℝ := 199 / 100
structure Law (μ : α → ℝ) : Prop where
  nn : ∀ i, 0 ≤ μ i
  mass : ∑ i, μ i = 1

def avg (μ f : α → ℝ) : ℝ := ∑ i, μ i * f i
def en (μ f : α → ℝ) : ℝ := avg μ fun i => f i ^ 2
def mom (μ f : α → ℝ) : ℝ := avg μ fun i => |f i| ^ p
def lp (μ f : α → ℝ) : ℝ := mom μ f ^ (1 / p)
/-- Change measure by the p-th power of a factor. If its moment vanishes,
restoration costs zero and the original law can be retained. -/
def tilt (μ c : α → ℝ) : α → ℝ :=
  if mom μ c = 0 then μ else fun i => μ i * |c i| ^ p / mom μ c
def ratio (h c : α → ℝ) : α → ℝ := fun i => h i / c i
def unif (α : Type) [Fintype α] : α → ℝ := fun _ => (Fintype.card α : ℝ)⁻¹

theorem unif_law (α : Type) [Fintype α] [Nonempty α] : Law (unif α) where
  nn _ := by unfold unif; positivity
  mass := by simp [unif, Fintype.card_ne_zero]
end FourBit.Positive
