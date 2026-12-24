module

public import Lifting.Collision.Growth
public import Lifting.Collision.Leaves

/-!
# From a one-hole estimate to strict polylogarithmic separation

The implication accepts the uniform capacity statement as its sole
mathematical input. The final instantiation is in `Hierarchy`.
-/

@[expose] public section

namespace Collision
open Finset
open scoped Classical

/-- Quantitative extraction of the lower bound. The budget includes
the ceiling of the logarithm of the number of pigeons, so the number
of slots in each hole is already at most `2^b`. -/
theorem lower_of_one_hole (k : ℕ) (hk : 2 ≤ k) (hbound :
    ∃ C : ℕ, ∀ {n ℓ a : ℕ}, 0 < ℓ → n = k * 2^ℓ + 1 → ℓ ≤ a →
    C * a^3 ≤ 2^ℓ →
    ∃ L : (Raw n ℓ → Raw n ℓ → ℝ) →ₗ[ℝ] ℝ, L (fun _ _ => 1) = 1 ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I ≤ 2^a →
      ∀ A B : I → Finset (Raw n ℓ),
      (∀ e : Fin k → I, Function.Injective e →
        ∃ w : Fin (k+1) → Fin n, Function.Injective w ∧
          ∀ x y, (∀ j, x ∈ A (e j) ∧ y ∈ B (e j)) →
            ∀ i j, z x y (w i) = z x y (w j)) →
      (∑ i, L (rect (A i) (B i))) ≤ (k:ℝ) - 1 + 1 / (2:ℝ)^(a+1)) :
    ∃ C ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ b, Cost k b (Problem k ℓ) → 2^ℓ ≤ C*b^3 := by
  obtain ⟨A,hA⟩ := hbound
  refine ⟨8*A,16+8*A, fun ℓ hℓ b hb => cubic_transfer hℓ ?_⟩
  apply lt_of_not_ge
  intro hsmall
  obtain ⟨L,hL,hcap⟩ := hA (n := k * 2^ℓ + 1) (by omega) rfl (by omega) hsmall
  refine excludes_of_capacity (R := Problem k ℓ) (a := ℓ+b) hk L hL ?_
    (hb.mono (by omega))
  intro I iI dI hi S T h
  refine hcap hi S T ?_
  intro e he
  obtain ⟨w,hw⟩ := h e he
  exact ⟨w,w.injective,fun x y hxy => hw x y hxy⟩

/-- Families indexed by the bit length of an address. For the explicit
lifted family at fixed `k`, each input has `15 * ℓ * (k * 2^ℓ + 1)`
bits. Its polylogarithmic costs are exactly costs polynomial in `ℓ+1`. -/
def PolyCost (k : ℕ) {X Y Z : ℕ → Type}
    (R : ∀ ℓ, X ℓ → Y ℓ → Z ℓ → Prop) : Prop :=
  ∃ C d : ℕ, ∀ ℓ, Cost k (C * (ℓ+1)^d) (R ℓ)

theorem PolyCost.succ {k : ℕ} {X Y Z : ℕ → Type} {R : ∀ ℓ, X ℓ → Y ℓ → Z ℓ → Prop}
    (h : PolyCost k R) (hk : 2 ≤ k) : PolyCost (k+1) R := by
  obtain ⟨C,d,hC⟩ := h
  refine ⟨C+1,d,fun ℓ => ((hC ℓ).succ hk).mono ?_⟩
  rw [Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.pow_pos (by omega)) _

theorem poly_upper (k : ℕ) : PolyCost (k+1) (Problem k) := by
  refine ⟨k+17,1,fun ℓ => (upper k ℓ).mono ?_⟩
  rw [pow_one, Nat.mul_add, Nat.mul_one, Nat.add_mul]
  omega

theorem strict_of_lower {k : ℕ}
    (hl : ∃ C ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ b, Cost k b (Problem k ℓ) → 2^ℓ ≤ C*b^3) :
    ¬ PolyCost k (Problem k) := by
  rintro ⟨D,d,hp⟩
  obtain ⟨C,m,hC⟩ := hl
  obtain ⟨ℓ,hℓ,hg⟩ := larger_than_polynomial (C*D^3) (d*3) m
  have h := hC ℓ hℓ _ (hp ℓ)
  rw [mul_pow, ← pow_mul, ← Nat.mul_assoc] at h
  exact not_lt_of_ge h hg

end Collision
