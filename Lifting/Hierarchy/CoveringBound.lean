/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.Budgets
public import Lifting.Hierarchy.Symmetry
import Mathlib.Tactic.Ring

/-!
# What a single witness can cover

The law on block inputs is uniform conditional on every masked bit being one.
Local substitution into Tribes transports this law, with possible repetitions
and collisions. It need not be the uniform law on exactly-one outputs.
-/

public section

namespace Cslib.Communication.Hierarchy

private theorem overhead_bound {m r C t : ℕ} (h : (m+1)*r ≤ C * (t+1)^C) :
    Nat.clog 2 (2*(m+1)*r+1) ≤ (C+2)*(t+1) := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  have ht : t + 1 ≤ 2^t := Nat.lt_two_pow_self
  have hb : (m+1)*r ≤ 2^(C + t*C) := by
    refine h.trans ?_
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left ht _)
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show C + t*C + 2 ≤ (C+2)*(t+1) by rw [Nat.add_mul, Nat.mul_succ, Nat.mul_comm C t]; omega))
  have := Nat.two_pow_pos (C + t*C)
  rw [Nat.mul_assoc, pow_add _ _ 2]
  omega

private theorem absorb_translation {b D t A : ℕ}
    (ht : 80*(2*A)^3 < t) (hl : t^4 ≤ 10*D^3) (hu : D ≤ b + A*(t+1)) :
    t^4 ≤ 80*b^3 := by
  have haux : ∀ u, D ≤ u + u → t^4 ≤ 80*u^3 := by
    intro u h
    calc
      _ ≤ 10*D^3 := hl
      _ ≤ 10*(u+u)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
      _ = _ := by ring
  by_cases h : A*(t+1) ≤ b
  · exact haux _ (by omega)
  have h' : A*(t+1) ≤ 2*A*t := by
    rw [Nat.mul_assoc, two_mul, Nat.mul_add, Nat.mul_one]
    have : A ≤ A*t := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hbad := haux (2*A*t) (by omega)
  rw [Nat.mul_pow, ← Nat.mul_assoc, show t^4 = t*t^3 by ring] at hbad
  exact (ht.not_ge (Nat.le_of_mul_le_mul_right hbad (Nat.pow_pos (by omega)))).elim

/-- On arbitrarily large instances every sound witness surviving on at least a
2^(-b) fraction of positives with at most 2^b refuting rectangles must pay
b ≥ t^(4/3) / 80^(1/3). The rectangles may overlap arbitrarily. -/
theorem block_cover_gap (rigid : WalshRigidity) (N : ℕ) :
    ∃ m ≥ N, N ≤ levelBudget 2 m ∧
      ∀ b (W : (Fin (copies 2 m) → Side m) → (Fin (copies 2 m) → Side m) → Prop),
        P 1 b W → (∀ x y, W x y → blocks m (copies 2 m) x y) →
        mass (blocks m (copies 2 m)) ≤ 2^b * mass W → levelBudget 2 m ^ 4 ≤ 80*b^3 := by
  obtain ⟨C, _, hC⟩ := block_size_bound rigid (k := 2) (by decide)
  obtain ⟨M, hM⟩ := budget_large rigid (k := 2) (by decide) (N+80*(2*(C+2))^3+1)
  obtain ⟨m, hm, hl⟩ := block_gap rigid (k := 2) (by decide) 10 1 (by decide) (by decide)
    (M+16+N)
  have ht := hM m (by omega)
  rw [one_mul] at hl
  refine ⟨m, by omega, by omega, fun b W hw hs hmass => ?_⟩
  have hD := (blocks_of_witness hw hs hmass).cost_le
  apply absorb_translation (A := C+2) (D := blockCost 2 m) (by omega) hl
  exact hD.trans (Nat.add_le_add_left (overhead_bound (hC m (by omega))) _)

/-- The block test gives a distribution on positive Tribes inputs. Measure
a witness by the number of preimages on the blocks. -/
theorem tribes_cover_gap (prices : HasRectanglePrices) (N : ℕ) :
    ∃ t ≥ N, ∃ m r : ℕ, ∃ a b : (Fin r → Side m) → Fin (2^t) → Fin (2^t) → Bool,
      (∀ x y, blocks m r x y ↔ tribes (2^t) (a x) (b y)) ∧
      ∀ u W, P 1 u W → (∀ x y, W x y → tribes (2^t) x y) →
        80*u^3 < t^4 → 2^u * mass (fun x y => W (a x) (b y)) < mass (blocks m r) := by
  obtain ⟨m, _, ht, h⟩ := block_cover_gap (walshRigidity_of_prices prices) N
  obtain ⟨a, b, hab⟩ := (blocks_mem (k := 2) (by decide) m).to_U
  rw [U_two] at hab
  refine ⟨_, ht, m, copies 2 m, a, b, hab, fun u W hw hs hu => ?_⟩
  by_contra! hbad
  exact hu.not_ge (h u (fun x y => W (a x) (b y))
    (S.pull (f := fun x y => ¬ W x y) hw a b)
    (fun x y hxy => (hab x y).mpr (hs _ _ hxy)) hbad)

end Cslib.Communication.Hierarchy
