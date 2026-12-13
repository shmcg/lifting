/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.CoveringBound
public import Lifting.Hierarchy.Moments

/-! # A uniform lower bound on the rank of consistent moments for block tests -/

public section

namespace Cslib.Communication.Hierarchy

open scoped Classical

private theorem mass_mono {X Y : Type} [Fintype X] [Fintype Y] {W H : X → Y → Prop}
    (h : ∀ x y, W x y → H x y) : mass W ≤ mass H := by
  let e : Vertices W → Vertices H := fun v => ⟨v.val, h _ _ v.property⟩
  exact Fintype.card_le_of_injective e (fun _ _ he => Subtype.ext (congrArg (fun z : Vertices H => z.val) he))

/-- On the hard lengths of the covering bound, a set of relative positive
mass at least 2^(-b) forces rank above 2^b over every field. The field need
not be the ternary field used in the rigidity argument. -/
theorem block_moment_gap (rigid : WalshRigidity) (N : ℕ) :
    ∃ m ≥ N, N ≤ levelBudget 2 m ∧
      ∀ b (W : (Fin (copies 2 m) → Side m) → (Fin (copies 2 m) → Side m) → Prop),
        80*b^3 < levelBudget 2 m ^ 4 →
        mass (blocks m (copies 2 m)) ≤ 2^b * mass W →
        ∀ (F : Type) [Field F],
          ¬ MomentBound F (fun x y => ¬blocks m (copies 2 m) x y) W (2^b) (b+1) := by
  obtain ⟨m, hm, ht, hgap⟩ := block_cover_gap rigid N
  refine ⟨m, hm, ht, fun b W hb hw F _ hμ => ?_⟩
  have hK : 2^b < 2^(b+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨H, hh, hn, hi⟩ := cover_iff_witness.mp
    ((cover_iff_moments F (Nat.succ_pos _) hK).mpr hμ)
  exact hb.not_ge (hgap b H hh (fun x y hy => by_contra fun hx => hn x y hx hy)
    (hw.trans (Nat.mul_le_mul_left _ (mass_mono hi))))

end Cslib.Communication.Hierarchy
