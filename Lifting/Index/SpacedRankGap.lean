/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- Adapted for the standalone Lifting package.

public import CslibFrontier.Init
public import Lifting.Index.Multilinear
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Lifting.Index.BalancedCorrelation
import Lifting.Index.SpacedAlternatingTree
import all Lifting.Index.RankGap
import Lifting.Index.SpacedTensorLevels
import Mathlib.Tactic.Ring

/-!
# From multilinear degree to rank with a fixed index gadget

Suppose a polynomial with nonzero full coefficient agrees on each answer set with
a polynomial missing at least `d` variables per monomial. We exhibit a matrix on repeated
inputs to the balanced eight-letter index gadget. If `k` times a common upper bound on
the local ranks covers its rank, then `2 ^ (d / 8) ≤ 18 * k`, over the original field.

In the tensor bases of the alternating tree, a monomial missing `a` variables only contributes
at pairs of levels summing to `2 * K + a`. Thus the full coefficient gives a diagonal block,
whereas each local matrix is supported on high rows or high columns. Choose `K` by counting
levels. Only the auxiliary matrix grows with the degree. The communicated letters stay fixed.

## Main result

* `Cslib.Communication.Lifting.Spaced.exists_rank_gap` constructs the rank witness, including
  the two local input maps. The quantitative conclusion uses natural numbers throughout.
-/

public section

namespace Cslib.Communication.Lifting.Spaced

open Finset

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]

private theorem rank_ratio {a s t m k : ℕ}
    (hs : 0 < s) (ht : t * 2 ^ a ≤ s * 9)
    (hm : s ≤ m) (hk : m ≤ k * (2 * t)) : 2 ^ a ≤ 18 * k := by
  apply Nat.le_of_mul_le_mul_right _ hs
  calc
    2 ^ a * s ≤ 2 ^ a * (k * (2 * t)) := Nat.mul_le_mul_left _ (hm.trans hk)
    _ = 2 * k * (t * 2 ^ a) := by ring
    _ ≤ 2 * k * (s * 9) := Nat.mul_le_mul_left _ ht
    _ = 18 * k * s := by ring

omit [DecidableEq ι] in
/-- An all-field rank witness from a degree gap. The restriction maps may repeat rows and
columns. In particular any cover of the rank by `k` local rank budgets costs exponentially
many terms in `d`. -/
theorem exists_rank_gap {I : Type*} {d : ℕ} (c : Finset ι → F) (e : I → Finset ι → F)
    (hc : c univ ≠ 0) (he : ∀ i S, Fintype.card ι < S.card + d → e i S = 0) :
    ∃ (A : Type u) (_ : Fintype A) (x : A → ι → Fin 8) (y : A → ι → BalancedTable (Fin 8))
      (M : Matrix A A F) (N : I → Matrix A A F) (r : ℕ),
      (∀ a b i, evalMultilinear c (fun j => decide (x a j ∈ (y b j).val)) =
        evalMultilinear (e i) (fun j => decide (x a j ∈ (y b j).val)) → M a b = N i a b) ∧
      (∀ i, (N i).rank ≤ r) ∧ ∀ k : ℕ, M.rank ≤ k * r → 2 ^ (d / 8) ≤ 18 * k := by
  classical
  obtain ⟨H, k, hk, hs, ht⟩ := exists_level_count ι (d / 8)
  obtain ⟨x, y, L, R, W, L', R', hL, hR, hd, hu⟩ := exists_alternatingTree F H
  let G := fun a b => decide (x a ∈ (y b).val)
  obtain ⟨M, N, agree, localRank, globalRank⟩ :=
    LevelMatrix.rank_bounds (t := 4 * (d / 8)) c e hc he G level hk (by omega) hL hR hd hu
  exact ⟨ι → Vertex H, inferInstance, fun a j => x (a j), fun b j => y (b j),
    M, N, _, agree, localRank, fun _ h => rank_ratio hs ht globalRank h⟩

end Cslib.Communication.Lifting.Spaced
