/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- Adapted for the standalone Lifting package.

public import Lifting.Index.SpacedLevelCount
public import Lifting.Index.TensorLevels
import all Lifting.Index.TensorLevels

/-! Tensor witnesses for the tree branching every fourth level. The only
change from the complete binary tree is the vertex type and its level map. -/

public section
namespace Cslib.Communication.Lifting.Spaced

open Finset

variable {H K : ℕ} {F : Type*} [CommSemiring F]

/-- Sum of tensor products indexed by all choices of levels adding to `K`. -/
def witness (ι : Type*) [Fintype ι] [DecidableEq ι]
    (W : ℕ → Matrix (Vertex H) (Vertex H) F) (K : ℕ) :
    Matrix (ι → Vertex H) (ι → Vertex H) F :=
  LevelMatrix.witness ι W K

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Vertex H → Vertex H → Bool} {W : ℕ → Matrix (Vertex H) (Vertex H) F}
    {L R : Matrix (Vertex H) (Vertex H) F}

/-- The full monomial selects exactly the diagonal indexed by weight-`K` tuples. -/
theorem witness_full (hK : K < H)
    (hdiag : ∀ j, j < H → ∀ a b,
      (L * (Matrix.of fun s t => if G s t then W j s t else 0) * R) a b =
        if a = b ∧ level a = j then 1 else 0)
    (x y : ι → Vertex H) :
    (tensorMatrix (fun _ : ι => L) *
      (Matrix.of fun a b : ι → Vertex H =>
        witness ι W K a b * ∏ i, (if G (a i) (b i) then (1 : F) else 0)) *
      tensorMatrix (fun _ : ι => R)) x y =
        if x = y ∧ wt x = K then 1 else 0 :=
  LevelMatrix.witness_full level (G := G) hK hdiag x y

/-- The sum of the row and column weights increases by one per omitted variable. -/
theorem witness_zero (hK : K < H)
    (hdiag : ∀ j, j < H → ∀ a b,
      (L * (Matrix.of fun s t => if G s t then W j s t else 0) * R) a b =
        if a = b ∧ level a = j then 1 else 0)
    (hstep : ∀ j, j < H → ∀ a b,
      level a + level b ≠ 2 * j + 1 → (L * W j * R) a b = 0)
    (S : Finset ι) (x y : ι → Vertex H)
    (h : wt x + wt y ≠ 2 * K + (Fintype.card ι - S.card)) :
    (tensorMatrix (fun _ : ι => L) *
      (Matrix.of fun a b : ι → Vertex H =>
        witness ι W K a b * ∏ i ∈ S, (if G (a i) (b i) then (1 : F) else 0)) *
      tensorMatrix (fun _ : ι => R)) x y = 0 :=
  LevelMatrix.witness_zero level (G := G) hK hdiag hstep S x y h

end Cslib.Communication.Lifting.Spaced
