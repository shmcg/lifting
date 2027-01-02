module

public import Lifting.Balanced.SOSMain
public import Lifting.FourBit.SoS.Recovery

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

theorem selector_rank : 2 ≤ (Matrix.of selector.g).rank := by
  apply (Balanced.not_factorable_iff_rank selector).mp
  rintro ⟨a,b,_,_,h⟩
  have he : selector.g 0 0 * selector.g 1 1 = selector.g 0 1 * selector.g 1 0 := by
    simp_rw [h]; ring
  norm_num [selector, Balanced.sgn, bit] at he

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def fiber (M : Addr ι → Col ι → ℝ) (z : Word ι) : ℝ :=
  𝔼 p : Col ι × Word ι, 𝔼 e, M (sampleWord p.1 z e) p.1

lemma fiber_eq (M : Addr ι → Col ι → ℝ) (z : Word ι) :
    fiber M z = 𝔼 b, (∑ x, if word x b = z then M x b else 0) / (2:ℝ)^Fintype.card ι := by
  have he (b : Col ι) : (∑ x, if word x b = z then M x b else 0) / (2:ℝ)^Fintype.card ι =
      𝔼 e, M (sampleWord b z e) b := by
    rw [sum_fiber (fun x => M x b), expect_eq_sum_div_card]
    simp
  simp_rw [he]
  rw [fiber, ← Finset.univ_product_univ, Finset.expect_product]
  simp


variable {n : ℕ}

theorem profile_eq_fiber (M : Addr (Fin n) → Col (Fin n) → ℝ) :
    Balanced.profile selector M = fiber M := by
  funext z
  rw [Balanced.profile, expect_comm, fiber_eq]
  refine expect_congr rfl fun b _ => ?_
  have entry (x : Addr (Fin n)) (i : Fin n) :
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

theorem fiber_close {M : Addr (Fin n) → Col (Fin n) → ℝ} {f : Word (Fin n) → ℝ} {ξ : ℝ}
    (h : ∀ x b, |M x b - f (word x b)| ≤ ξ) (z : Word (Fin n)) :
    |fiber M z - f z| ≤ ξ := by
  rw [fiber, ← Fintype.expect_const (ι := Col (Fin n) × Word (Fin n)) (f z),
    ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun p _ => ?_)
  rw [← Fintype.expect_const (ι := Word (Fin n)) (f z), ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun e _ => ?_)
  simpa only [word_sampleWord] using h (sampleWord p.1 z e) p.1

end SOSLift
