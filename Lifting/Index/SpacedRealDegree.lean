/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- Adapted for the standalone Lifting package.

public import CslibFrontier.Init
public import Lifting.Index.Balanced16
public import Lifting.Index.Multilinear
public import Mathlib.Algebra.Field.Defs
import CslibFrontier.Computability.Communication.Operations
import Lifting.Index.DegreePower
import Lifting.Index.DegreeDuality
import Lifting.Index.ProtocolRank
import Lifting.Index.SpacedRankGap

/-!
# Constant-size lifting of Boolean-cube Nullstellensatz degree to real communication

The balanced sixteen-letter comparison simulation gives a bit protocol on
balanced eight-letter inputs. The spaced tree supplies a rank witness on exactly
that domain. Running 64 independent copies absorbs the factor 18 and the floor
in the rank bound, including at depth zero.
-/

public section

namespace Cslib.Communication.Lifting.Spaced

open Cslib.Logic.PL.StabbingPlanes

variable {ι I : Type*} [Fintype ι]

/-- On balanced eight-address inputs, any degree gap is at most eight times the
bit depth. The product protocol concatenates 64 independent runs. -/
theorem le_bit_depth_of_degree_gap {F : Type*} [Field F] {d : ℕ}
    (r : (ι → Bool) → I → Prop) (c : Finset ι → F) (e : I → Finset ι → F)
    (hc : c Finset.univ ≠ 0) (he : ∀ i S, Fintype.card ι < S.card + d → e i S = 0)
    (hr : ∀ z i, r z i → evalMultilinear c z = evalMultilinear (e i) z)
    (p : Protocol (ι → Fin 8) (ι → BalancedTable (Fin 8)) I)
    (hp : ∀ x y, r (fun j => decide (x j ∈ (y j).val)) (p.run x y)) : d ≤ 8 * p.depth := by
  classical
  let ps (l : Fin 64) : Protocol (Fin 64 × ι → Fin 8)
      (Fin 64 × ι → BalancedTable (Fin 8)) I :=
    p.comap (fun x j => x (l, j)) (fun y j => y (l, j))
  let P := Protocol.runAll ps id
  have hP : P.depth ≤ 64 * p.depth :=
    Protocol.depth_runAll_le (fun l => by simp only [ps, Protocol.depth_comap, le_refl])
  obtain ⟨c', e', hc', he', hr'⟩ := exists_degree_gap_power 64 c e r hc he hr
  obtain ⟨A, hA, x, y, M, N, t, hMN, hN, hgap⟩ := exists_rank_gap c' e' hc' he'
  have hle : M.rank ≤ P.leafCount * t := by
    apply P.rank_le_leafCount_mul x y M N _ hN
    intro a b
    apply hMN
    apply hr'
    intro l
    simp only [P, Protocol.run_runAll, id_eq, ps, Protocol.run_comap]
    exact hp (fun j => x a (l, j)) (fun j => y b (l, j))
  have hpow : 2 ^ (64 * d / 8) ≤ 2 ^ (5 + P.depth) := by
    rw [pow_add]
    exact (hgap _ hle).trans (Nat.mul_le_mul (by decide) P.leafCount_le_two_pow_depth)
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

/-- The polynomial partition bound on the eight-address bit protocol itself. -/
theorem exists_partition_of_bit_protocol (F : Type*) [Field F] [Fintype I]
    (r : (ι → Bool) → I → Prop)
    (p : Protocol (ι → Fin 8) (ι → BalancedTable (Fin 8)) I)
    (hp : ∀ x y, r (fun j => decide (x j ∈ (y j).val)) (p.run x y)) :
    ∃ e : I → Finset ι → F, (∀ i S, 8 * p.depth < S.card → e i S = 0) ∧
      (∀ z i, ¬ r z i → evalMultilinear (e i) z = 0) ∧
      ∀ z, (∑ i, evalMultilinear (e i) z) = 1 := by
  by_contra h
  obtain ⟨c, e, hc, he, hr⟩ :=
    exists_degree_gap_of_no_partition (d := 8 * p.depth + 1) (r := r) (F := F) h
  exact Nat.not_succ_le_self _ (le_bit_depth_of_degree_gap r c e hc he hr p hp)

/-- Over any field, a gap of `d` between a full-degree polynomial and its local
representatives forces at least `d / 26024` comparisons. -/
theorem le_real_depth_of_degree_gap {F : Type*} [Field F] {d : ℕ}
    (r : (ι → Bool) → I → Prop) (c : Finset ι → F) (e : I → Finset ι → F)
    (hc : c Finset.univ ≠ 0) (he : ∀ i S, Fintype.card ι < S.card + d → e i S = 0)
    (hr : ∀ z i, r z i → evalMultilinear c z = evalMultilinear (e i) z)
    (p : RealProtocol (ι → Fin 16) (ι → BalancedTable (Fin 16)) I)
    (hp : ∀ x y, r (fun j => decide (x j ∈ (y j).val)) (p.run x y)) : d ≤ 26024 * p.depth := by
  obtain ⟨P, hP, hrun⟩ := exists_balanced16_protocol r p hp
  exact (le_bit_depth_of_degree_gap r c e hc he hr P hrun).trans
    ((Nat.mul_le_mul_left 8 hP).trans_eq (Nat.mul_assoc 8 3253 p.depth).symm)

/-- A real comparison protocol for the lookup lift of a relation gives one polynomial
per answer, supported on its valid inputs. Their sum is one everywhere and the degrees
are bounded by `26024` times the depth. Encode a promise by allowing all answers outside it. -/
theorem exists_partition_of_real_protocol (F : Type*) [Field F] [Fintype I]
    (r : (ι → Bool) → I → Prop)
    (p : RealProtocol (ι → Fin 16) (ι → BalancedTable (Fin 16)) I)
    (hp : ∀ x y, r (fun j => decide (x j ∈ (y j).val)) (p.run x y)) :
    ∃ e : I → Finset ι → F, (∀ i S, 26024 * p.depth < S.card → e i S = 0) ∧
      (∀ z i, ¬ r z i → evalMultilinear (e i) z = 0) ∧
      ∀ z, (∑ i, evalMultilinear (e i) z) = 1 := by
  by_contra h
  obtain ⟨c, e, hc, he, hr⟩ :=
    exists_degree_gap_of_no_partition (d := 26024 * p.depth + 1) (r := r) (F := F) h
  exact Nat.not_succ_le_self _ (le_real_depth_of_degree_gap r c e hc he hr p hp)

/-- The same degree bound for unrestricted sixteen-entry tables follows by
restricting Bob's inputs to the middle layer. -/
theorem exists_partition_of_index16_protocol (F : Type*) [Field F] [Fintype I]
    (r : (ι → Bool) → I → Prop)
    (p : RealProtocol (ι → Fin 16) (ι → Fin 16 → Bool) I)
    (hp : ∀ x y, r (fun j => y j (x j)) (p.run x y)) :
    ∃ e : I → Finset ι → F, (∀ i S, 26024 * p.depth < S.card → e i S = 0) ∧
      (∀ z i, ¬ r z i → evalMultilinear (e i) z = 0) ∧
      ∀ z, (∑ i, evalMultilinear (e i) z) = 1 := by
  let read (y : ι → BalancedTable (Fin 16)) (j : ι) (a : Fin 16) := decide (a ∈ (y j).val)
  have h := exists_partition_of_real_protocol F r (p.comap id read) (by
    intro x y
    rw [RealProtocol.run_comap]
    exact hp x (read y))
  rwa [RealProtocol.depth_comap] at h

end Cslib.Communication.Lifting.Spaced
