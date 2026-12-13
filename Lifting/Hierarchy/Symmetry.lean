/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.Blocks
public import Lifting.Hierarchy.Cover

/-!
# Independent symmetries of masked inner products
-/

@[expose] public section

namespace Cslib.Communication.Hierarchy

variable {m r : ℕ}

private abbrev Seed (m : ℕ) := Word m × Word m × Bool

private def leftShift (g : Seed m) (x : Side m) : Side m :=
  (x.1 + g.1, x.2 + (∑ i, x.1 i * g.2.1 i) + g.2.2)

private def rightShift (g : Seed m) (y : Side m) : Side m :=
  (y.1 + g.2.1, y.2 + ((∑ i, g.1 i * y.1 i) + ∑ i, g.1 i * g.2.1 i) + g.2.2)

private theorem value_shift (g : Seed m) (x y : Side m) :
    value (leftShift g x) (rightShift g y) = value x y := by
  have cancel (a b c d e w : Bool) :
      a + b + c + (d + b + w) + (e + c + w) = a + d + e := by
    calc
      _ = a + d + e + (b + b) + (c + c) + (w + w) := by ac_rfl
      _ = _ := by simp [BooleanRing.add_self]
  simp only [value, leftShift, rightShift, Pi.add_apply, add_mul]
  simp only [mul_add, Finset.sum_add_distrib]
  exact cancel _ _ _ _ _ _

private theorem seed_unique {g h : Seed m} (x y : Side m)
    (hx : leftShift g x = leftShift h x) (hy : rightShift g y = rightShift h y) : g = h := by
  have hu : g.1 = h.1 := add_left_cancel (congrArg Prod.fst hx)
  have hv : g.2.1 = h.2.1 := add_left_cancel (congrArg Prod.fst hy)
  refine Prod.ext hu (Prod.ext hv ?_)
  exact add_left_cancel (by simpa only [leftShift, hv] using congrArg Prod.snd hx)

/-- The new words determine both word offsets. Alice's new mask determines
the final seed bit, and the required inner product fixes Bob's mask. -/
private theorem seed_exists (x y X Y : Side m) (h : value x y = value X Y) :
    ∃ g, leftShift g x = X ∧ rightShift g y = Y := by
  let g : Seed m := (X.1 - x.1, Y.1 - y.1, X.2 - (x.2 + ∑ i, x.1 i * (Y.1 - y.1) i))
  have ha : leftShift g x = X := by simp [leftShift, g]
  have hb : (rightShift g y).1 = Y.1 := add_sub_cancel _ _
  refine ⟨g, ha, Prod.ext hb ?_⟩
  have he := (value_shift g x y).trans h
  rw [ha, value, value, hb] at he
  exact add_left_cancel he

/-- Independent local shifts of the blocks preserve all masked values,
and carry every positive input uniformly over the positive fiber. -/
theorem blocks_shifts (m r : ℕ) : UniformShifts (blocks m r) := by
  let a (g : Fin r → Seed m) (x : Fin r → Side m) (i : Fin r) := leftShift (g i) (x i)
  let b (g : Fin r → Seed m) (y : Fin r → Side m) (i : Fin r) := rightShift (g i) (y i)
  have happ (g : Fin r → Seed m) (x y : Fin r → Side m) :
      blocks m r (a g x) (b g y) ↔ blocks m r x y := by
    simp only [blocks, masked, a, b, value_shift]
  refine ⟨Fin r → Seed m, inferInstance, inferInstance, a, b, fun g x y => (happ g x y).mp, ?_⟩
  intro x y hxy
  let act (g : Fin r → Seed m) :
      {p : (Fin r → Side m) × (Fin r → Side m) // blocks m r p.1 p.2} :=
    ⟨(a g x, b g y), (happ g x y).mpr hxy⟩
  have bij : Function.Bijective act := by
    constructor
    · intro g h e
      have hg : (a g x, b g y) = (a h x, b h y) := congrArg Subtype.val e
      funext i
      exact seed_unique (x i) (y i) (congrFun (Prod.mk.inj hg).1 i) (congrFun (Prod.mk.inj hg).2 i)
    · rintro ⟨⟨X, Y⟩, hXY⟩
      choose g hg hg' using fun i => seed_exists (x i) (y i) (X i) (Y i)
        (Eq.trans (hxy i) (Eq.symm (hXY i)))
      exact ⟨g, Subtype.ext (Prod.ext (funext hg) (funext hg'))⟩
  exact ⟨Equiv.ofBijective act bij, fun _ => rfl⟩

private theorem blocks_size (m r : ℕ) :
    Fintype.card ((Fin r → Side m) × (Fin r → Side m)) = 2 ^ (2 * (m + 1) * r) := by
  have h : Fintype.card (Side m) = 2 ^ (m + 1) := by simp [Side, Word, pow_succ]
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, h, ← pow_mul, ← pow_add,
    Nat.mul_assoc, two_mul]

/-- If one sound witness with at most `2 ^ b` refutations accepts at
least a `2⁻ᵇ` fraction of the positive pairs, translating it gives an exact
second-level protocol for the whole block test. -/
theorem blocks_of_witness {b : ℕ} {W : (Fin r → Side m) → (Fin r → Side m) → Prop}
    (hW : P 1 b W) (hsound : ∀ x y, W x y → blocks m r x y)
    (hmass : mass (blocks m r) ≤ 2 ^ b * mass W) :
    S 2 (b + Nat.clog 2 (2 * (m + 1) * r + 1)) (blocks m r) :=
  UniformShifts.of_witness (blocks_shifts m r) (blocks_size m r).le hW hsound hmass

end Cslib.Communication.Hierarchy
