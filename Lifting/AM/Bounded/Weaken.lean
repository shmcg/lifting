/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.Bounded.Protocol

/-! # Monotonicity of stable protocol bounds -/

@[expose] public section

noncomputable section
namespace UAM.Bounded

variable {n : ℕ} {H H' : W n → W n → W n → Prop} {R : W n → W n → Prop}
  {ε ε' B B' L L' : ℝ}

/-- One may strengthen the promise and increase the allowed error, split
sensitivity, or transcript length. -/
theorem Solves.weaken (sol : Solves H R ε B L) (hH : ∀ d x y, H' d x y → H d x y)
    (e : ε ≤ ε') (b : B ≤ B') (l : L ≤ L') : Solves H' R ε' B' L' := by
  obtain ⟨Z, hz, hn, P, E, h⟩ := sol
  refine ⟨Z, hz, hn, P, E, h.nonneg, h.total, h.factor, ?_, h.size.trans l, h.sound,
    fun d x y h' => (h.complete d x y (hH d x y h')).trans e⟩
  intro x y
  obtain ⟨G, hg, hs, ht⟩ := h.stable x y
  exact ⟨G, hg, fun d => (hs d).trans b, ht⟩

end UAM.Bounded
