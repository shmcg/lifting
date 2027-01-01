module
public import CslibFrontier.Computability.Communication.Rectangle
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Algebraic tilings from deterministic protocols -/

public section
namespace AlgebraicCycle
open Cslib.Communication

/-- One indicator matrix per leaf, with its original label. The indicator
factors over either player's consistency set, including unreachable leaves. -/
theorem protocol_tiles (K : Type*) [Field K] {U V Z : Type*} [Fintype U] [Fintype V]
    (p : Protocol U V Z) :
    ∃ (label : Fin p.leafCount → Z) (T : Fin p.leafCount → Matrix U V K),
      (∀ u v, ∑ j, T j u v = 1) ∧
      (∀ j u v, T j u v ≠ 0 → label j = p.run u v) ∧
      (∑ j, (T j).rank) ≤ 2 ^ p.depth := by
  classical
  let T (j : Fin p.leafCount) : Matrix U V K :=
    Matrix.of fun u v => if p.leaf u v = j then 1 else 0
  refine ⟨p.leafOutput, T, ?_, ?_, ?_⟩
  · intro u v
    simp [T]
  · intro j u v h
    have hj : p.leaf u v = j := by
      by_contra hne
      exact h (ite_eq_right hne)
    rw [p.run_eq_leafOutput_leaf, hj]
  · have bound (j : Fin p.leafCount) : (T j).rank ≤ 1 := by
      let a (u : U) : K := if u ∈ p.leafAlice j then 1 else 0
      let b (v : V) : K := if v ∈ p.leafBob j then 1 else 0
      have eq : T j = Matrix.vecMulVec a b := by
        ext u v
        simp only [T, Matrix.of_apply, Matrix.vecMulVec_apply, a, b, ite_mul, one_mul,
          zero_mul, ← ite_and, Protocol.leaf_eq_iff]
      rw [eq]
      exact Matrix.rank_vecMulVec_le a b
    apply le_trans _ p.leafCount_le_two_pow_depth
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => bound j)

end AlgebraicCycle
