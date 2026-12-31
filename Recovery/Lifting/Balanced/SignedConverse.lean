import Lifting.Balanced.SignedParity

/-! The one-letter rank-one bound already implies the exact spectral estimate. -/
noncomputable section
namespace Balanced

open Finset
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y]

def SignedRecovery (G : Gadget X Y) (l : ℝ) : Prop :=
  ∀ (n : ℕ) (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ),
    weightedMass l (profile G (fun x y => u x * v y)) ≤
      √(𝔼 x, u x ^ 2) * √(𝔼 y, v y ^ 2)

namespace Signed

private lemma mean_one {Z : Type} [Fintype Z] (f : Z → ℝ) :
    (𝔼 x : Fin 1 → Z, f (x 0)) = 𝔼 a, f a := by
  rw [mean_cons (n := 0)]
  simp

private lemma two_masks (f : Finset (Fin 1) → ℝ) :
    (∑ s, f s) = f ∅ + f {0} := by
  let e : Bool ≃ Finset (Fin 1) :=
    { toFun := fun b => if b then ∅ else {0}
      invFun := fun s => decide (0 ∉ s)
      left_inv := by intro b; cases b <;> simp
      right_inv := by
        intro s
        ext i
        have hi : i = 0 := Subsingleton.elim _ _
        by_cases h : 0 ∈ s <;> simp [h, hi] }
  rw [← e.sum_comp, Fintype.sum_bool]
  rfl

private lemma mixed (G : Gadget X Y) {l : ℝ} (hl : 0 ≤ l) (h : SignedRecovery G l)
    (u : X → ℝ) (v : Y → ℝ) :
    (𝔼 x, u x * ((𝔼 y, v y) + l * 𝔼 y, G.g x y * v y)) ≤
      √(𝔼 x, u x ^ 2) * √(𝔼 y, v y ^ 2) := by
  have hh := h 1 (fun x => u (x 0)) (fun y => v (y 0))
  unfold weightedMass at hh
  rw [two_masks] at hh
  simp only [fourier_profile, prod_empty, prod_singleton, card_empty, card_singleton,
    pow_zero, pow_one, one_mul, mul_one] at hh
  have he₁ :
      (𝔼 (x : Fin 1 → X), 𝔼 y : Fin 1 → Y, u (x 0) * v (y 0)) =
      𝔼 x, u x * 𝔼 y, v y := by
    simp_rw [← mul_expect, mean_one v]
    exact mean_one (fun a => u a * 𝔼 y, v y)
  have he₂ :
      (𝔼 (x : Fin 1 → X), 𝔼 y : Fin 1 → Y, u (x 0) * v (y 0) * G.g (x 0) (y 0)) =
      𝔼 x, u x * 𝔼 y, G.g x y * v y := by
    simp_rw [mul_assoc, mul_comm (v _) (G.g _ _), ← mul_expect,
      show ∀ a, (𝔼 y : Fin 1 → Y, G.g a (y 0) * v (y 0)) = 𝔼 y, G.g a y * v y from fun a => mean_one (fun y => G.g a y * v y)]
    exact mean_one (fun a => u a * 𝔼 y, G.g a y * v y)
  rw [he₁, he₂, mean_one (fun x => u x ^ 2), mean_one (fun y => v y ^ 2)] at hh
  simp only [mul_add, mul_left_comm (u _) l, expect_add_distrib, ← mul_expect]
  exact (add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_left (le_abs_self _) hl)).trans hh

end Signed

theorem signed_iff_spectral [Nonempty X] (G : Gadget X Y) {l : ℝ} (hl : 0 ≤ l) :
    SignedRecovery G l ↔ Spectral G l := by
  refine ⟨?_, fun hs _ u v => Signed.rankOne hl hs u v⟩
  intro h v
  let u := fun x => (𝔼 y, v y) + l * 𝔼 y, G.g x y * v y
  have hu : (𝔼 x, u x ^ 2) ≤ √(𝔼 x, u x ^ 2) * √(𝔼 y, v y ^ 2) := by
    refine le_trans ?_ (Signed.mixed G hl h u v)
    exact le_of_eq (expect_congr rfl fun x _ => sq _)
  have h₁ : (0 : ℝ) ≤ 𝔼 x, u x ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have h₂ : (0 : ℝ) ≤ 𝔼 y, v y ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have h₃ : (𝔼 x, u x ^ 2) ≤ 𝔼 y, v y ^ 2 := by
    rcases h₁.eq_or_lt with he | hp
    · exact he.symm.le.trans h₂
    have hh := pow_le_pow_left₀ h₁ hu 2
    rw [mul_pow, Real.sq_sqrt h₁, Real.sq_sqrt h₂, sq] at hh
    exact le_of_mul_le_mul_left hh hp
  have ht : (𝔼 x, l * 𝔼 y, G.g x y * v y) = 0 := by
    rw [← mul_expect, expect_comm]
    simp_rw [← expect_mul, G.col, zero_mul]
    simp
  apply le_trans _ h₃
  unfold u
  simp only [add_sq, expect_add_distrib, Fintype.expect_const]
  rw [← mul_expect _ _ (2 * 𝔼 y, v y), ht, mul_zero, add_zero]

theorem exists_signed_iff_rank [Nonempty X] [Nonempty Y] (G : Gadget X Y) :
    (∃ l : ℝ, 1 < l ∧ SignedRecovery G l) ↔ 2 ≤ (Matrix.of G.g).rank := by
  rw [← not_factorable_iff_rank, ← exists_spectral_iff]
  exact exists_congr fun _ => and_congr_right fun hl => signed_iff_spectral G (by linarith)

end Balanced

