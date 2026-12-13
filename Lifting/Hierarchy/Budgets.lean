/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.Separation

/-!
# Fixed polylogarithmic budgets

Before embedding the block family in a complete tree, it has only polynomially
many input bits as a function of the easy budget. Thus one can pad the hard
instances to any prescribed positive integer power of the logarithm.
-/

public section

namespace Cslib.Communication.Hierarchy

variable {k a : ℕ}

/-- Size of a block instance, in bits per party. -/
theorem block_size_bound (rigid : WalshRigidity) (hk : 1 ≤ k) :
    ∃ C : ℕ, 0 < C ∧ ∀ m ≥ 16,
      (m+1) * copies k m ≤ C * (levelBudget k m + 1)^C := by
  obtain ⟨R, _, hr⟩ := ipCost_lower rigid hk
  refine ⟨R + 2*k + 2, by omega, fun m hm => ?_⟩
  let q := ipCost k m + 1
  have hmq : m+1 ≤ (R+1)*q^(2*k) := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add (hr m hm) (Nat.pow_pos (Nat.succ_pos _))
  have hq : q ≤ levelBudget k m + 1 := by unfold q levelBudget; omega
  calc
    (m+1) * copies k m ≤ ((R+1)*q^(2*k))*q^2 := Nat.mul_le_mul_right _ hmq
    _ = (R+1) * q^(2*k+2) := by rw [Nat.mul_assoc, Nat.pow_add]
    _ ≤ _ := Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left hq _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))

/-- This uses only rigidity. For each fixed positive integer power of log N,
the easy side has that cost and the hard side pays a power 2k/(2k−1) of it
on arbitrarily large instances. The per-party input length N is 2^n. -/
theorem prescribed_budget (rigid : WalshRigidity) (hk : 1 ≤ k) (ha : 1 ≤ a) :
    ∃ F : (n : ℕ) → Word (2^n) → Word (2^n) → Prop,
      (∀ n, P k (n^a) (F n)) ∧ ∃ K : ℕ, 0 < K ∧
      ∀ N, ∃ n ≥ N, ∀ b, S k b (F n) → (n^a)^(2*k) ≤ K*b^(2*k-1) := by
  apply padding hk (d := 2*k) (by omega) ha
  obtain ⟨C, hC, hsize⟩ := block_size_bound rigid hk
  let d := 2*k
  have hd : 2 ≤ d := by unfold d; omega
  let B := d^d + 1
  have hB : 1 * d^d < B * (d-1)^(d-1) :=
    (by simp [B] : 1 * d^d < B).trans_le
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  refine ⟨C, B, hC, Nat.succ_pos _, fun T => ?_⟩
  obtain ⟨N, hN⟩ := budget_large rigid hk T
  obtain ⟨m, hm, hgap⟩ := block_gap rigid hk B 1 (by decide) hB (N+16)
  refine ⟨levelBudget k m, hN m (by omega), Fin (copies k m) → Side m, inferInstance,
    Fintype.card_pos, ?_, blocks m (copies k m), blocks_mem hk m, fun b hb => ?_⟩
  · have hcard : Fintype.card (Side m) = 2^(m+1) := by simp [Side, Word, pow_succ]
    rw [Fintype.card_fun, Fintype.card_fin, hcard, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (hsize m (by omega))
  · rw [one_mul] at hgap
    exact hgap.trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hb.cost_le _))

/-- Strict separation for every fixed positive level and fixed positive
integer power of the log. The quantifier over A permits every constant factor. -/
theorem fixed_budget_separation (prices : HasRectanglePrices) (hk : 1 ≤ k) (ha : 1 ≤ a) :
    ∃ F : (n : ℕ) → Word (2^n) → Word (2^n) → Prop,
      (∀ n, P k (n^a) (F n)) ∧ ∀ A N : ℕ, ∃ n ≥ N, ¬ S k (A * n^a) (F n) := by
  obtain ⟨F, hf, hl⟩ := prescribed_budget (walshRigidity_of_prices prices) hk ha
  exact ⟨F, hf, beyond_budget (by omega : 2 ≤ 2*k) ha hl⟩

end Cslib.Communication.Hierarchy
