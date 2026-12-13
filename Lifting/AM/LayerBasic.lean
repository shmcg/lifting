/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Spectral
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Polynomial.Roots

/-! # Extracting the Bernstein coefficient at a fixed overlap -/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM.Spectral

/-- The action on monomials of the Bernstein coefficient functional at index a in degree m. -/
def LayerEval (m a : ℕ) (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ k : ℕ, k ≤ m → L (fun p => p^k) = (a.choose k : ℝ) / m.choose k

open Polynomial Finset in
/-- Polynomial evaluation is injective over the reals. Choose a linear
left inverse and read off the required weighted sum of coefficients. -/
theorem layer_exists (m a : ℕ) : ∃ L, LayerEval m a L := by
  let E : ℝ[X] →ₗ[ℝ] (ℝ → ℝ) :=
    LinearMap.pi (fun p => (aeval p : ℝ[X] →ₐ[ℝ] ℝ).toLinearMap)
  have hE (f : ℝ[X]) (p : ℝ) : E f p = f.eval p := by
    change aeval p f = f.eval p
    simp
  have hi : Function.Injective E := by
    intro f g h
    exact Polynomial.funext fun p => by rw [← hE, ← hE, h]
  obtain ⟨R, hR⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let T : ℝ[X] →ₗ[ℝ] ℝ :=
    ∑ i ∈ range (m+1), ((a.choose i : ℝ) / m.choose i) • lcoeff ℝ i
  refine ⟨T.comp R, fun k hk => ?_⟩
  have hX : E (X^k) = fun p => p^k := by ext p; simp [hE]
  have hr : R (E (X^k)) = X^k := DFunLike.congr_fun hR (X^k)
  rw [← hX, LinearMap.comp_apply, hr]
  simp [T, LinearMap.sum_apply, coeff_X_pow, hk]

end Cslib.Communication.Hierarchy.AM.Spectral
