module

public import Lifting.Collision.DimensionLower
public import Lifting.Collision.DimensionUpper
public import Lifting.Collision.OneHole

/-! # Exponential separation between successive arities of Schur states -/

@[expose] public section

namespace Collision

/-- The lower bound permits positive overlap on an invalid label, up to the
specified inverse polynomial tolerance. -/
theorem dimension_lower (k : ℕ) (hk : 2 ≤ k) :
    ∃ C ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ d, HasStates k d (tolerance k d) (Problem k ℓ) →
      2^ℓ ≤ C*(Nat.clog 2 d)^3 :=
  dimension_lower_of_one_hole k hk (oneHoleStrong k hk)

/-- For the same relation, the larger arity admits polynomial dimension,
while at arity k the cube of the bit length of the dimension is Ω(N). -/
theorem dimension_hierarchy (k : ℕ) (hk : 2 ≤ k) :
    (∀ ℓ, HasStates (k+1) (2^ℓ + (k*2^ℓ+1)*(2^ℓ)^15) 0 (Problem k ℓ)) ∧
    (∃ C ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ d, HasStates k d 0 (Problem k ℓ) →
      2^ℓ ≤ C*(Nat.clog 2 d)^3) := by
  refine ⟨fun ℓ => dimension_upper k ℓ (by omega), ?_⟩
  obtain ⟨C,m,h⟩ := dimension_lower k hk
  refine ⟨C,m,fun ℓ hℓ d hd => h ℓ hℓ d (hd.mono ?_)⟩
  unfold tolerance
  positivity

end Collision
