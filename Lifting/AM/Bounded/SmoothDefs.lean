/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.Bounded.WeightDefs
public import Lifting.AM.UAM.Noise

/-! # Scores and potentials for a fixed search history -/

@[expose] public noncomputable section
namespace UAM.Bounded

variable {n : ℕ} {I : Type} [Fintype I]

def point (b : ℕ) (A B p : W n → I → ℝ) (E : W n) : ℝ :=
  wtScore b (A E) (B E) (p E)

def upd (A p : W n → I → ℝ) (E : W n) (i : I) : ℝ := A E i + 0.05 * p E i

def phi (b : ℕ) (τ : ℝ) (D : W n) (A B : W n → I → ℝ) : ℝ :=
  smooth τ D (fun E => cost b (A E) (B E))

def mid (b : ℕ) (A B p : W n → I → ℝ) (j : I) (E : W n) : ℝ :=
  orient b (A E) (B E) (p E) j

end UAM.Bounded
