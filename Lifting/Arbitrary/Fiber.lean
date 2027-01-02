import Lifting.Arbitrary.Basic
import Lifting.Balanced.Signed

/-! The density formula in Basic is the uniform conditional expectation
over each nonempty fiber. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Arbitrary
open Balanced (Word)
open Balanced.Signed (tensorMean)
variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

def fiber (G : Gadget X Y) (z : Word n) :
    Finset ((Fin n → X) × (Fin n → Y)) := by
  classical
  exact univ.filter fun a => ∀ i, G.g (a.1 i) (a.2 i) = z i

lemma profile_one (G : Gadget X Y) (z : Word n) :
    profile G (fun _ _ => 1) z = 1 := by
  simp only [profile, one_mul]
  have h (x : Fin n → X) :
      (𝔼 y : Fin n → Y, ∏ i, G.dens (z i) (x i) (y i)) =
      ∏ i, 𝔼 y, G.dens (z i) (x i) y :=
    tensorMean (fun i y => G.dens (z i) (x i) y)
  simp_rw [h]
  rw [tensorMean (fun i x => 𝔼 y, G.dens (z i) x y)]
  simp only [G.dens_mean, prod_const_one]

private lemma fiber_scaled (G : Gadget X Y)
    (M : (Fin n → X) → (Fin n → Y) → ℝ) (z : Word n) :
    profile G M z =
      ((∏ i, (G.freq (z i))⁻¹) / ((Fintype.card (Fin n → X) : ℝ) * Fintype.card (Fin n → Y))) *
        ∑ a ∈ fiber G z, M a.1 a.2 := by
  classical
  have h (x : Fin n → X) (y : Fin n → Y) :
      M x y * (∏ i, G.dens (z i) (x i) (y i)) =
      (∏ i, (G.freq (z i))⁻¹) * (if ∀ i, G.g (x i) (y i) = z i then M x y else 0) := by
    split
    · rename_i he
      simp [Gadget.dens,Gadget.edge,he,mul_comm (M x y)]
    · rename_i he
      push Not at he
      obtain ⟨i,hi⟩ := he
      have hz : G.dens (z i) (x i) (y i) = 0 := by simp [Gadget.dens,Gadget.edge,hi]
      rw [prod_eq_zero (mem_univ i) hz, mul_zero, mul_zero]
  simp only [profile,h,Fintype.expect_eq_sum_div_card,fiber,sum_filter,Fintype.sum_prod_type,
    div_eq_mul_inv, ← sum_mul, ← mul_sum]
  ring

theorem fiber_nonempty (G : Gadget X Y) (z : Word n) :
    (fiber G z).Nonempty := by
  by_contra h
  have ht := fiber_scaled G (fun _ _ => 1) z
  rw [profile_one, not_nonempty_iff_eq_empty.mp h, sum_empty, mul_zero] at ht
  exact one_ne_zero ht

theorem profile_eq_fiber (G : Gadget X Y)
    (M : (Fin n → X) → (Fin n → Y) → ℝ) (z : Word n) :
    profile G M z = 𝔼 a ∈ fiber G z, M a.1 a.2 := by
  have ht := fiber_scaled G (fun _ _ => 1) z
  simp only [profile_one, sum_const, nsmul_eq_mul, mul_one] at ht
  rw [fiber_scaled, expect_eq_sum_div_card, eq_div_iff
    (Nat.cast_ne_zero.mpr (card_pos.mpr (fiber_nonempty G z)).ne')]
  rw [mul_right_comm, ← ht, one_mul]

lemma rect_bound (G : Gadget X Y) {u : (Fin n → X) → ℝ} {v : (Fin n → Y) → ℝ}
    (hu : ∀ x, u x = 0 ∨ u x = 1) (hv : ∀ y, v y = 0 ∨ v y = 1) (z : Word n) :
    |profile G (fun x y => u x * v y) z| ≤ 1 := by
  rw [profile_eq_fiber]
  rw [abs_of_nonneg (expect_nonneg (fun a _ => mul_nonneg (by rcases hu a.1 with h|h <;> simp [h]) (by rcases hv a.2 with h|h <;> simp [h])))]
  refine expect_le (fiber_nonempty G z) ?_
  intro a _
  rcases hu a.1 with h|h <;> rcases hv a.2 with k|k <;> norm_num [h,k]

end Arbitrary
