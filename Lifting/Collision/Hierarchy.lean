module

public import Lifting.Collision.Lower
public import Lifting.Collision.OneHole

/-!
# Strict communication hierarchy for fixed-label collisions

At every arity `k ≥ 2`, combining the one-hole bound with the explicit
tree construction gives a strict separation. The quantitative lower bound
is in cubed form to avoid any convention about real cube roots.
-/

@[expose] public section

namespace Collision

/-- For each fixed arity, an input with `N = 2^ℓ` holes requires a budget
of at least `Ω(N^(1/3))` at arity `k`. -/
theorem lower (k : ℕ) (hk : 2 ≤ k) :
    ∃ C ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ b, Cost k b (Problem k ℓ) → 2^ℓ ≤ C*b^3 :=
  lower_of_one_hole k hk (oneHole k hk)

/-- The two quantitative bounds concern the same lifted search family. -/
theorem hierarchy (k : ℕ) (hk : 2 ≤ k) :
    (∀ ℓ, Cost (k+1) (k+17*ℓ) (Problem k ℓ)) ∧
    (∃ C ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ b, Cost k b (Problem k ℓ) → 2^ℓ ≤ C*b^3) :=
  ⟨upper k,lower k hk⟩

/-- Containment for every family, and an explicit separating family. -/
theorem strict (k : ℕ) (hk : 2 ≤ k) :
    (∀ {X Y Z : ℕ → Type} {R : ∀ ℓ, X ℓ → Y ℓ → Z ℓ → Prop},
        PolyCost k R → PolyCost (k+1) R) ∧
    PolyCost (k+1) (Problem k) ∧ ¬ PolyCost k (Problem k) :=
  ⟨fun h => h.succ hk, poly_upper k, strict_of_lower (lower k hk)⟩

end Collision
