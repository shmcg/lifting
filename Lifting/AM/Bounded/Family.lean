/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Model
public import Lifting.AM.UAM.Noise
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Families of rectangles with bounded multiplicity on disjoint inputs

A candidate is a set of labels, all of which must be active on the same
side. At a split, an accurate orientation distinguishes candidates active
on Alice's side from those active on Bob's side in expectation over the
auxiliary noise.
-/

@[expose] public section

noncomputable section
namespace UAM.Bounded

abbrev Cand (c r : ℕ) := {S : Finset (Lab c) // S.card = r}

theorem cand_card (c r : ℕ) : Fintype.card (Cand c r) ≤ 2^(r*(c+1)) := by
  unfold Cand Lab
  rw [Fintype.card_finset_len, Fintype.card_fin]
  refine (Nat.choose_le_pow _ _).trans ?_
  rw [← pow_mul, Nat.mul_comm c r]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left r (Nat.le_succ c))

def active {c r : ℕ} (a : Lab c → Bool) (S : Cand c r) : Prop :=
  ∀ i ∈ S.val, a i = true

structure Family (n c k : ℕ) where
  A : W n → Lab c → Bool
  B : W n → Lab c → Bool
  bound : ∀ x y, apart x y →
    (Finset.univ.filter (fun i => A x i = true ∧ B y i = true)).card ≤ k

variable {n c k r : ℕ}

def Found (C : Family n c k) (x y : W n) : Prop :=
  ∃ i, C.A x i = true ∧ C.B y i = true

def Accurate (C : Family n c k) (τ : ℝ) (χ : Cand c r → W n → ℝ)
    (D x y : W n) : Prop :=
  (∀ S, active (C.A x) S → 0.99 ≤ smooth τ D (χ S)) ∧
  (∀ S, active (C.B y) S → smooth τ D (χ S) ≤ 0.01)

end UAM.Bounded
