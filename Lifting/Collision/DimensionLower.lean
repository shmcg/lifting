module

public import Lifting.Collision.Dimension

/-! # Robust asymptotic lower bound from a one-hole capacity functional -/

@[expose] public section

namespace Collision

open Finset

/-- For an arity-k Schur representation of dimension d, a single hole needs
only (k-1)d+1 rounded rectangles. For large ℓ its logarithmic cost is covered
by ℓ + ceil(log₂ d). -/
private theorem states_card_le {k ℓ d : ℕ} (hk : 2 ≤ k) (hℓ : k ≤ ℓ) (hd : 0 < d) :
    (k-1)*d+1 ≤ 2^(ℓ + Nat.clog 2 d) := by
  rw [pow_add]
  have hp : k ≤ 2^ℓ := hℓ.trans (Nat.lt_two_pow_self.le)
  refine le_trans ?_ (Nat.mul_le_mul hp (Nat.le_pow_clog (by decide : 1 < 2) d))
  have he : k*d = (k-1)*d+d := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  omega

/-- The strengthened capacity statement controls the cost of the rounding
error even when invalid overlaps are allowed up to the specified tolerance. -/
theorem dimension_lower_of_one_hole (k : ℕ) (hk : 2 ≤ k) (hbound :
    ∃ C : ℕ, ∀ {n ℓ a : ℕ}, 0 < ℓ → n = k * 2^ℓ + 1 → ℓ ≤ a →
    C * a^3 ≤ 2^ℓ →
    ∃ L : (Raw n ℓ → Raw n ℓ → ℝ) →ₗ[ℝ] ℝ, L (fun _ _ => 1) = 1 ∧
    (∀ A B, |L (rect A B)| ≤ 1) ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I ≤ 2^a →
      ∀ A B : I → Finset (Raw n ℓ),
      (∀ e : Fin k → I, Function.Injective e →
        ∃ w : Fin (k+1) → Fin n, Function.Injective w ∧
          ∀ x y, (∀ j, x ∈ A (e j) ∧ y ∈ B (e j)) →
            ∀ i j, z x y (w i) = z x y (w j)) →
      (∑ i, L (rect (A i) (B i))) ≤ (k:ℝ) - 1 + 1 / (2:ℝ)^(a+1)) :
    ∃ C ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ d, HasStates k d (tolerance k d) (Problem k ℓ) →
      2^ℓ ≤ C*(Nat.clog 2 d)^3 := by
  obtain ⟨A,hA⟩ := hbound
  refine ⟨8*A,16+8*A+k, fun ℓ hℓ d h => cubic_transfer (by omega) ?_⟩
  apply lt_of_not_ge
  intro hsmall
  obtain ⟨L,h1,hL,hcap⟩ := hA (n := k * 2^ℓ + 1) (by omega) rfl (by omega) hsmall
  have hcard := states_card_le hk (show k ≤ ℓ by omega) h.1
  refine states_obstruction hk hcard L h1 hL ?_ h
  intro S T hst
  refine hcap ((Fintype.card_fin _).le.trans hcard) S T ?_
  intro e he
  obtain ⟨w,hw⟩ := hst e he
  exact ⟨w,w.injective,fun x y hxy => hw x y hxy⟩

end Collision
