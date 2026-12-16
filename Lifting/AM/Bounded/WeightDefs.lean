/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Base

/-! # One copy of the bounded-multiplicity search -/

@[expose] public noncomputable section
namespace UAM.Bounded
open Real

variable {I : Type} [Fintype I]

def weight (A B : I → ℝ) (j : I) : ℝ := exp (-(A j + B j))

def reserve (b : ℕ) : ℝ := exp (-201 * (b:ℝ))

def massSum (b : ℕ) (A B : I → ℝ) : ℝ := reserve b + ∑ j, weight A B j

def cost (b : ℕ) (A B : I → ℝ) : ℝ := log (massSum b A B)

def wtScore (b : ℕ) (A B p : I → ℝ) : ℝ :=
  (∑ j, weight A B j * p j) / massSum b A B

def orient (b : ℕ) (A B p : I → ℝ) (j : I) : ℝ :=
  wtScore b A B p + min (reserve b / massSum b A B) (B j / (200*(b:ℝ)))

end UAM.Bounded
