/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.Formula

/-!
# Block inner product and absorption of a parity guess

The mask makes both signs of a block local substitutions of one function.
The number of blocks is a separate parameter. In particular we need no
upper bound on the optimal cost sharper than the trivial left-input bound.
-/

@[expose] public section

namespace Cslib.Communication.Hierarchy

abbrev Side (m : ℕ) := Word m × Bool

def value {m : ℕ} (x y : Side m) : Bool := (∑ i, x.1 i * y.1 i) + x.2 + y.2

def masked (m : ℕ) (x y : Side m) : Prop := value x y = true

/-- All of the independent masked inner products equal one. -/
def blocks (m r : ℕ) (x y : Fin r → Side m) : Prop := ∀ i, masked m (x i) (y i)

noncomputable def ipCost (k m : ℕ) := cost k (masked m)

/-- We use this many blocks to cover every choice of block count in the recurrence. -/
noncomputable def copies (k m : ℕ) := (ipCost k m + 1)^2

noncomputable def blockCost (k m : ℕ) := cost k (blocks m (copies k m))

noncomputable def levelBudget (k m : ℕ) := ipCost k m + Nat.clog 2 (copies k m)

variable {k m r t : ℕ}

theorem ipCost_le (hk : 1 ≤ k) (m : ℕ) : ipCost k m ≤ m + 1 := by
  exact (S.enumerate hk (t := m+1) (by simp [Side, Word, pow_succ]) (masked m)).cost_le

theorem ip_le (hk : 1 ≤ k) (m : ℕ) : S k (ipCost k m) (ip m) := by
  apply ((cost_spec hk (masked m)).pull (fun x : Word m => (x, false))
    (fun y : Word m => (y, false))).congr
  intro x y
  simp [masked, value, ip, Bool.add_eq_xor]

theorem masked_dual (hk : 1 ≤ k) (m : ℕ) : P k (ipCost k m) (masked m) := by
  apply ((cost_spec hk (masked m)).pull (fun x : Side m => (x.1, !x.2)) id).congr
  intro x y
  change (∑ i, x.1 i * y.1 i) + (!x.2) + y.2 = true ↔ ¬ value x y = true
  unfold value
  cases (∑ i, x.1 i * y.1 i) <;> cases x.2 <;> cases y.2 <;> decide

/-- Combining block tests under AND adds only the log of the number of blocks. -/
theorem blocks_easy (hk : 1 ≤ k) (m r : ℕ) (hr : 0 < r) :
    P k (ipCost k m + Nat.clog 2 r) (blocks m r) := by
  let : NeZero r := ⟨hr.ne'⟩
  have h (i : Fin r) : S k (ipCost k m)
      (fun x y : Fin r → Side m => ¬ masked m (x i) (y i)) :=
    S.pull (f := fun x y => ¬ masked m x y) (masked_dual hk m)
      (fun x : Fin r → Side m => x i) (fun y : Fin r → Side m => y i)
  rw [add_comm]
  apply (S.merge (g := fun i (x y : Fin r → Side m) => ¬masked m (x i) (y i))
    (b := Nat.clog 2 r) hk (by rw [Fintype.card_fin]; exact Nat.le_pow_clog (by decide) r) h).congr
  intro x y
  simp only [blocks, not_forall]

theorem blocks_mem (hk : 1 ≤ k) (m : ℕ) :
    P k (levelBudget k m) (blocks m (copies k m)) :=
  blocks_easy hk m _ (Nat.pow_pos (Nat.succ_pos _))

end Cslib.Communication.Hierarchy
