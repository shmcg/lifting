/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.Approximation
public import Lifting.Hierarchy.Geometry
public import Lifting.Hierarchy.Recurrence
public import Lifting.Hierarchy.Sharp
public import Lifting.Hierarchy.Universal
public import Lifting.Hierarchy.Padding

/-!
# Separating Σₖ from Πₖ at fixed communication cost

The proof takes Walsh rigidity as a hypothesis. Geometry.lean derives it
from the properties of Euclidean rectangle prices.
We use integer powers throughout. For d = 2k, the inequality b t^d ≤ a u^(d−1)
says that the hard cost u is at least (b/a)^(1/(d−1)) t^(d/(d−1)).
The arbitrarily large budgets t need not be the same for different a,b.
-/

public section

namespace Cslib.Communication.Hierarchy

variable {k : ℕ}

/-- Log-rank at most O_k((t+1)^k) and Walsh rigidity give a cost lower bound
of order m^(1/(2k)) for either sign of masked inner product. -/
theorem ipCost_lower (rigid : WalshRigidity) (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ m, 16 ≤ m → m ≤ C * (ipCost k m + 1)^(2*k) := by
  obtain ⟨A, hA, hr⟩ := rigid
  obtain ⟨B, ha⟩ := sign_approximation k hk
  refine ⟨A * (B+1)^2, Nat.mul_pos hA (Nat.pow_pos (by omega)), ?_⟩
  intro m hm
  obtain ⟨M, he, hM⟩ := ha (ip_le hk m)
  have h := hr m hm M _ he hM
  have hp : 1 ≤ (ipCost k m + 1)^k := Nat.pow_pos (by omega)
  apply h.trans
  rw [Nat.mul_assoc, Nat.mul_comm 2 k, Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [Nat.succ_mul]; omega) _)

/-- Infinitely many hard conjunctions. The two parameters `a,b` allow any
strict rational lower approximation to the leading constant raised to d−1. -/
theorem block_gap (rigid : WalshRigidity) (hk : 1 ≤ k) (a b : ℕ) (hb : 0 < b)
    (hab : b * (2*k)^(2*k) < a * (2*k-1)^(2*k-1)) :
    ∀ N, ∃ m ≥ N, b * levelBudget k m ^ (2*k) ≤ a * blockCost k m ^ (2*k-1) := by
  obtain ⟨C, hC, hlo⟩ := ipCost_lower rigid hk
  exact growth_clog (ipCost k) (blockCost k) (2*k) C (by omega) hC hlo
    (fun m _ => ipCost_step hk m) a b hb hab

/-- Large enough length forces the easy-side budget above any fixed threshold. -/
theorem budget_large (rigid : WalshRigidity) (hk : 1 ≤ k) (T : ℕ) :
    ∃ N, ∀ m ≥ N, T ≤ levelBudget k m := by
  obtain ⟨C, _, hlo⟩ := ipCost_lower rigid hk
  refine ⟨16 + C * T^(2*k), fun m hm => ?_⟩
  have h : T ≤ ipCost k m := by
    by_contra! hu
    have := (hlo m (by omega)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu (2*k)))
    omega
  exact h.trans (Nat.le_add_right _ _)

/-- For each fixed k ≥ 1, the complete formula has Πₖ cost at most t and
Σₖ cost at least (b/a)^(1/(2k−1)) t^(2k/(2k−1)) for arbitrarily large t.
The constants a and b are independent of the input length. -/
theorem hierarchy_of_rigidity (rigid : WalshRigidity) (hk : 1 ≤ k)
    (a b : ℕ) (hb : 0 < b) (hab : b * (2*k)^(2*k) < a * (2*k-1)^(2*k-1)) :
    ∀ T : ℕ, ∃ t ≥ T, P k t (U k t) ∧
      ∀ u, S k u (U k t) → b * t^(2*k) ≤ a * u^(2*k-1) := by
  intro T
  obtain ⟨N, hN⟩ := budget_large rigid hk T
  obtain ⟨m, hm, hgap⟩ := block_gap rigid hk a b hb hab N
  refine ⟨levelBudget k m, hN m hm, U_mem _ _, fun u hu => ?_⟩
  have hle : blockCost k m ≤ u := (U_hard (blocks_mem hk m) hu).cost_le
  exact hgap.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _))

/-- The main theorem from the Euclidean rectangle-price properties.
For each fixed k the exponent in the Σₖ lower bound is 2k/(2k−1). -/
theorem hierarchy_of_prices (prices : HasRectanglePrices) (hk : 1 ≤ k)
    (a b : ℕ) (hb : 0 < b) (hab : b * (2*k)^(2*k) < a * (2*k-1)^(2*k-1)) :
    ∀ T : ℕ, ∃ t ≥ T, P k t (U k t) ∧
      ∀ u, S k u (U k t) → b * t^(2*k) ≤ a * u^(2*k-1) :=
  hierarchy_of_rigidity (walshRigidity_of_prices prices) hk a b hb hab

/-- Square Tribes. Every rational b/a below 27/256 gives the displayed
inequality infinitely often. Taking cube roots gives the constant 3/4^(4/3). -/
theorem tribes_gap (prices : HasRectanglePrices) (a b : ℕ) (hb : 0 < b)
    (hab : b * 256 < a * 27) :
    ∀ T : ℕ, ∃ t ≥ T, P 2 t (tribes (2^t)) ∧
      ∀ u, S 2 u (tribes (2^t)) → b * t^4 ≤ a * u^3 := by
  intro T
  obtain ⟨t, ht, _, h⟩ := hierarchy_of_prices prices (k := 2) (by decide) a b hb hab T
  rw [U_two] at h
  exact ⟨t, ht, tribes_mem t, h⟩

/-- The complete tree has Πₖ cost at most t. For each constant A,
its Σₖ cost exceeds A times t for arbitrarily large t. -/
theorem no_linear_flip (prices : HasRectanglePrices) (hk : 1 ≤ k) (A T : ℕ) :
    ∃ t ≥ T, P k t (U k t) ∧ ¬ S k (A*t) (U k t) := by
  let d := 2*k
  have hd : 2 ≤ d := by unfold d; omega
  let a := d^d + 1
  have ha : 1 * d^d < a * (d-1)^(d-1) :=
    (by simp [a] : 1 * d^d < a).trans_le
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  obtain ⟨t, ht, hp, hl⟩ := hierarchy_of_prices prices hk a 1 (by decide) ha
    (T + a*A^(d-1) + 1)
  refine ⟨t, by omega, hp, fun h => ?_⟩
  have h' : t ≤ a * A^(d-1) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by omega : 0 < t) (n := d-1))
    rw [← Nat.pow_succ', show (d-1).succ = d by omega]
    simpa only [one_mul, Nat.mul_pow, Nat.mul_assoc, d] using hl _ h
  omega

end Cslib.Communication.Hierarchy
