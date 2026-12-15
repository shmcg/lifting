/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lifting.Index.Balanced16
public import Lifting.Lines.Blocks
import Lifting.Lines.Unique

/-!
# Critical block sensitivity lower bounds for balanced indexing

A protocol induces a selector. At a critical input, its disjoint sensitive
blocks embed the unique-intersection promise with one-sided error. The
bound for real comparisons follows by the 16-to-8 simulation.
-/

public section

namespace Cslib.Communication.Lifting.Lines
open Cslib.Logic.PL.StabbingPlanes
variable {ι Z : Type} [Fintype ι] {r : (ι → Bool) → Z → Prop} {k : ℕ}

/-- Every deterministic bit protocol for the 8-address lift has depth at least
the critical block sensitivity divided by 288. -/
theorem bit_of_cbs (h : CbsAtLeast r k)
    (q : Protocol (ι → Fin 8) (ι → BalancedTable (Fin 8)) Z)
    (hq : ∀ x y, r (fun i => decide (x i ∈ (y i).val)) (q.run x y)) :
    k ≤ 288 * q.depth := by
  classical
  obtain ⟨f, hf, ht⟩ := tests_of_protocol r q hq
  obtain ⟨n, z, y, hk, hs⟩ := h f hf
  obtain ⟨p, hd, hzero, hone⟩ := ht n z y hs
  exact hk.trans (unique_bound p hd hzero hone)

/-- Transfer critical block sensitivity to real comparisons on 16 addresses. -/
theorem real_of_cbs (h : CbsAtLeast r k)
    (p : RealProtocol (ι → Fin 16) (ι → BalancedTable (Fin 16)) Z)
    (hp : ∀ x y, r (fun i => decide (x i ∈ (y i).val)) (p.run x y)) :
    k ≤ 288 * 50672 * p.depth := by
  obtain ⟨q, hd, hq⟩ := exists_balanced16_protocol r p hp
  rw [Nat.mul_assoc]
  exact (bit_of_cbs h q hq).trans (Nat.mul_le_mul_left _ hd)

end Cslib.Communication.Lifting.Lines
