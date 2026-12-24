module

public import Lifting.Collision.Hierarchy
public import Lifting.Collision.DimensionHierarchy
public import Lifting.Collision.Ordinary

/-!
# The fixed-label collision hierarchy

* `Collision.hierarchy` gives the two communication bounds on the same relation.
* `Collision.strict` proves containment for all families and separation by this one.
* `Collision.geometric_gap` compares ordinary PSD rank of the shifted witness
  count with the dimensions of the fixed-label Schur-state representations.
* `Collision.triple_vs_pair` specializes the communication gap to ordinary PPP.

Here N = 2^ℓ and k is fixed. Each input consists of kN+1 words of ℓ masked
inner product bits. A witness is an unordered set of k+1 distinct indices,
returned in any order. The shift in `geometric_gap` is fixed independently
of the dimension. See `Collision.ordinary_psd` for the full interval of shifts.
-/
public section
namespace Collision

/-- A single explicit family witnesses both the communication separation
and the gap between polynomial and exponential structured dimensions. -/
theorem geometric_gap (k : ℕ) (hk : 2 ≤ k) :
    (∀ ℓ ≥ k, PSD (shifted k ℓ (1 / (2:ℝ)^((2^ℓ : ℕ)^2))) (rankBound k (2^ℓ))) ∧
    (∀ ℓ, HasStates (k+1) (2^ℓ + (k*2^ℓ+1)*(2^ℓ)^15) 0 (Problem k ℓ)) ∧
    (∃ C ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ d, HasStates k d (tolerance k d) (Problem k ℓ) →
      2^ℓ ≤ C*(Nat.clog 2 d)^3) := by
  refine ⟨?_, (dimension_hierarchy k hk).1, dimension_lower k hk⟩
  intro ℓ hℓ
  refine ordinary_psd k ℓ (by omega) (one_div_le_one_div_of_le (by positivity) ?_)
  have h : ℓ ≤ (2^ℓ : ℕ)^2 := by
    rw [pow_two]
    exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have he : k+1 ≤ (2:ℕ)^((2^ℓ : ℕ)^2) :=
    (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_right (by decide) (hℓ.trans h))
  exact_mod_cast he

/-- Triple search is cheap for triple collisions and hard for fixed-label PPP. -/
theorem triple_vs_pair :
    (∀ ℓ, Cost 3 (2+17*ℓ) (Problem 2 ℓ)) ∧
    (∃ C ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ b, Cost 2 b (Problem 2 ℓ) → 2^ℓ ≤ C*b^3) :=
  hierarchy 2 (by decide)

end Collision
