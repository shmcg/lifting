module

public import Lifting.FourBit.Factors

/-!
# Costs for the two-address budget
-/

@[expose] public section
noncomputable section
namespace FourBit.Positive
variable {α : Type} [Fintype α]

/-- The Lp norm over the suffix law and a uniform leading symbol. -/
def whole (μ : α → ℝ) (u : α → Fin 4 → ℝ) : ℝ :=
  (avg μ (fun x => mean (fun i => |u x i| ^ p))) ^ (1 / p)

/-- The product bound for one pair of columns, in the original suffix law. -/
def pairCost (μ c h m d : α → ℝ) : ℝ :=
  lp μ c * lp μ m * (Real.sqrt (1 + 1.8 * en (tilt μ c) (ratio h c)) *
    Real.sqrt (1 + 0.95 * en (tilt μ m) (ratio d m)))

end FourBit.Positive
