module

public import Lifting.Balanced.Signed

@[expose] public section

/-! The density formula in Basic is the uniform conditional expectation
over each nonempty fiber. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Balanced
variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

def fiber (G : Gadget X Y) (z : Word n) :
    Finset ((Fin n → X) × (Fin n → Y)) := by
  classical
  exact univ.filter fun a => ∀ i, G.g (a.1 i) (a.2 i) = sgn (z i)

lemma profile_one [Nonempty X] [Nonempty Y] (G : Gadget X Y) (z : Word n) :
    profile G (fun _ _ => 1) z = 1 := by
  unfold profile
  have h (x : Fin n → X) : (𝔼 y : Fin n → Y, ∏ i, (1 + sgn (z i) * G.g (x i) (y i))) = 1 := by
    rw [Signed.tensorMean (fun i y => 1 + sgn (z i) * G.g (x i) y)]
    simp only [expect_add_distrib, ← mul_expect, G.row, Fintype.expect_const, mul_zero,
      add_zero, prod_const_one]
  simp only [one_mul, h, Fintype.expect_const]

private lemma fiber_scaled (G : Gadget X Y)
    (M : (Fin n → X) → (Fin n → Y) → ℝ) (z : Word n) :
    profile G M z =
      (2^n / ((Fintype.card (Fin n → X) : ℝ) * Fintype.card (Fin n → Y))) *
        ∑ a ∈ fiber G z, M a.1 a.2 := by
  classical
  have h (x : Fin n → X) (y : Fin n → Y) :
      M x y * (∏ i, (1 + sgn (z i) * G.g (x i) (y i))) =
      2^n * (if ∀ i, G.g (x i) (y i) = sgn (z i) then M x y else 0) := by
    split
    · rename_i he
      have he' (i : Fin n) : 1 + sgn (z i) * G.g (x i) (y i) = 2 := by
        rw [he i]; cases z i <;> norm_num [sgn]
      simp only [he', prod_const, card_univ, Fintype.card_fin, mul_comm (M x y)]
    · rename_i he
      push Not at he
      obtain ⟨i,hi⟩ := he
      have hz : 1 + sgn (z i) * G.g (x i) (y i) = 0 := by
        rcases G.sign (x i) (y i) with hx|hx <;> rw [hx] at hi ⊢ <;>
          cases h : z i <;> norm_num [sgn,h] at hi <;> norm_num [sgn]
      rw [prod_eq_zero (mem_univ i) hz, mul_zero, mul_zero]
  simp only [profile,h,Fintype.expect_eq_sum_div_card,fiber,sum_filter,Fintype.sum_prod_type,
    div_eq_mul_inv, ← sum_mul, ← mul_sum]
  ring

theorem fiber_nonempty [Nonempty X] [Nonempty Y] (G : Gadget X Y) (z : Word n) :
    (fiber G z).Nonempty := by
  by_contra h
  have ht := fiber_scaled G (fun _ _ => 1) z
  rw [profile_one, not_nonempty_iff_eq_empty.mp h, sum_empty, mul_zero] at ht
  exact one_ne_zero ht

theorem profile_eq_fiber [Nonempty X] [Nonempty Y] (G : Gadget X Y)
    (M : (Fin n → X) → (Fin n → Y) → ℝ) (z : Word n) :
    profile G M z = 𝔼 a ∈ fiber G z, M a.1 a.2 := by
  have ht := fiber_scaled G (fun _ _ => 1) z
  simp only [profile_one, sum_const, nsmul_eq_mul, mul_one] at ht
  rw [fiber_scaled, expect_eq_sum_div_card, eq_div_iff
    (Nat.cast_ne_zero.mpr (card_pos.mpr (fiber_nonempty G z)).ne')]
  rw [mul_right_comm, ← ht, one_mul]

end Balanced
