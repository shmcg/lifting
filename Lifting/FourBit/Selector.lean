module

public import Lifting.Balanced.Basic
public import Lifting.FourBit.Gadget

@[expose] public section

/-! # The signed selector as a balanced gadget

The balanced convention assigns sign −1 to true. Use this encoding for
both the gadget and the output word so their fibers agree exactly.
-/

noncomputable section
open Finset
open scoped BigOperators
namespace SOSLift
open Gadget

def selector : Balanced.Gadget (Fin 4) (Fin 4) where
  g x b := Balanced.sgn (bit x b)
  sign := by intro x b; cases bit x b <;> simp [Balanced.sgn]
  row := by
    intro x
    fin_cases x <;> simp +decide [Fintype.expect_eq_sum_div_card, Fin.sum_univ_four, Balanced.sgn, bit]
  col := by
    intro b
    fin_cases b <;> simp +decide [Fintype.expect_eq_sum_div_card, Fin.sum_univ_four, Balanced.sgn, bit]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Average over a uniform column and the uniform address sampled in that column. -/
def fiber (M : (ι → Fin 4) → (ι → Fin 4) → ℝ) (z : ι → Bool) : ℝ :=
  𝔼 b, 𝔼 e, M (sampleWord b z e) b

lemma fiber_eq (M : (ι → Fin 4) → (ι → Fin 4) → ℝ) (z : ι → Bool) :
    fiber M z = 𝔼 b, (∑ x, if word x b = z then M x b else 0) / (2:ℝ)^Fintype.card ι := by
  unfold fiber
  refine expect_congr rfl fun b _ => ?_
  rw [sum_fiber (fun x => M x b), expect_eq_sum_div_card]
  simp

variable {n : ℕ}

theorem profile_eq_fiber (M : (Fin n → Fin 4) → (Fin n → Fin 4) → ℝ) :
    Balanced.profile selector M = fiber M := by
  funext z
  rw [Balanced.profile, expect_comm, fiber_eq]
  refine expect_congr rfl fun b _ => ?_
  have entry (x : Fin n → Fin 4) (i : Fin n) :
      1 + Balanced.sgn (z i) * selector.g (x i) (b i) =
        if word x b i = z i then (2 : ℝ) else 0 := by
    change 1 + Balanced.sgn (z i) * Balanced.sgn (word x b i) = _
    cases word x b i <;> cases z i <;> norm_num [Balanced.sgn]
  simp only [entry, Fintype.prod_ite_zero, ← funext_iff, prod_const, card_univ,
    Fintype.card_fin, Fintype.expect_eq_sum_div_card, Fintype.card_fun, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [show (4 : ℝ)^n = 2^n * 2^n by rw [← mul_pow]; norm_num]
  field_simp
  simp [Finset.mul_sum, mul_ite, mul_comm]

theorem fiber_close {M : (Fin n → Fin 4) → (Fin n → Fin 4) → ℝ} {f : (Fin n → Bool) → ℝ} {ξ : ℝ}
    (h : ∀ x b, |M x b - f (word x b)| ≤ ξ) (z : Fin n → Bool) :
    |fiber M z - f z| ≤ ξ := by
  rw [fiber, ← Fintype.expect_const (ι := Fin n → Fin 4) (f z), ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun b _ => ?_)
  rw [← Fintype.expect_const (ι := Fin n → Bool) (f z), ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun e _ => ?_)
  simpa only [word_sampleWord] using h (sampleWord b z e) b

end SOSLift
