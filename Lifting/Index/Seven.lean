module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Averaging over seven addresses

This is the vector fourth-moment estimate for seven-sets used in the
one-sided hitting argument. The proof counts all seven-subsets directly.
A single address occurs in 5005 of the 11440 samples. Two distinct
addresses occur together in 2002. For centered vectors this gives a
mean square of 3/35 times the variance. Comparing each sample with its
complement also gives a pointwise bound of 9/7 times the variance.
-/

public section

open Finset
open scoped BigOperators RealInnerProductSpace
namespace Cslib.Communication.Lifting.Seven

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev samples := (Finset.univ : Finset (Fin 16)).powersetCard 7

private theorem card_samples : samples.card = 11440 := by
  rw [samples, card_powersetCard, card_univ, Fintype.card_fin]
  decide

private theorem single_count (i : Fin 16) :
    (samples.filter fun V => i ∈ V).card = 5005 := by
  have h := card_filter_powersetCard_subset {i} univ 7 (subset_univ _) (by simp)
  simp only [singleton_subset_iff, card_univ, Fintype.card_fin, card_singleton] at h
  exact h.trans (by decide)

private theorem pair_count (i j : Fin 16) (hij : i ≠ j) :
    (samples.filter fun V => i ∈ V ∧ j ∈ V).card = 2002 := by
  have h := card_filter_powersetCard_subset {i, j} univ 7 (subset_univ _)
    (by rw [card_pair hij]; decide)
  simp only [insert_subset_iff, singleton_subset_iff, card_univ, Fintype.card_fin,
    card_pair hij] at h
  exact h.trans (by decide)

private theorem sum_linear (f : Fin 16 → ℝ) :
    (∑ V ∈ samples, ∑ i ∈ V, f i) = 5005 * ∑ i, f i := by
  calc
    _ = ∑ V ∈ samples, ∑ i, if i ∈ V then f i else 0 := by simp [sum_ite_mem]
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, sum_const, single_count, nsmul_eq_mul]
      norm_num

private theorem sum_quadratic (f : Fin 16 → Fin 16 → ℝ) :
    (∑ V ∈ samples, ∑ i ∈ V, ∑ j ∈ V, f i j) =
      2002 * (∑ i, ∑ j, f i j) + 3003 * ∑ i, f i i := by
  calc
    _ = ∑ V ∈ samples, ∑ i, ∑ j, if i ∈ V ∧ j ∈ V then f i j else 0 := by
      refine sum_congr rfl fun V _ => ?_
      simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
    _ = _ := by
      rw [sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm, mul_sum]
      conv_rhs =>
        rhs
        rw [← sum_ite_eq_of_mem univ i (fun j => 3003 * f i j) (mem_univ i)]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      by_cases hij : i = j
      · subst j
        simp only [and_self, single_count, ↓reduceIte]
        norm_num
        ring
      · rw [pair_count i j hij]
        simp [hij]

private noncomputable def avg7 (x : Fin 16 → E) (V : Finset (Fin 16)) : E :=
  (7 : ℝ)⁻¹ • (∑ i ∈ V, x i)

private theorem center_linear (x : Fin 16 → E) (h : ∑ i, x i = 0) (m : E) :
    (∑ V ∈ samples, ⟪m, avg7 x V⟫) = 0 := by
  simp only [avg7, real_inner_smul_right, inner_sum, ← mul_sum]
  rw [sum_linear (fun i => ⟪m, x i⟫), ← inner_sum, h, inner_zero_right, mul_zero, mul_zero]

private theorem center_quad (x : Fin 16 → E) (h : ∑ i, x i = 0) :
    (∑ V ∈ samples, ‖avg7 x V‖ ^ 2) =
      11440 * (3 / 35) * ((∑ i, ‖x i‖ ^ 2) / 16) := by
  simp only [avg7, ← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
    sum_inner, inner_sum, ← mul_sum]
  rw [sum_quadratic (fun i j => ⟪x j, x i⟫)]
  have hz : (∑ i, ∑ j, ⟪x j, x i⟫) = 0 := by
    simp only [← sum_inner, h, inner_zero_left, sum_const_zero]
  rw [hz]
  ring

omit [InnerProductSpace ℝ E] in
private theorem norm_partial (x : Fin 16 → E) (V : Finset (Fin 16)) :
    ‖∑ i ∈ V, x i‖ ^ 2 ≤ (V.card : ℝ) * ∑ i ∈ V, ‖x i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le V x) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq V (fun _ => (1 : ℝ)) (fun i => ‖x i‖)

private theorem center_bound (x : Fin 16 → E) (h : ∑ i, x i = 0) (V : Finset (Fin 16))
    (hV : V ∈ samples) :
    ‖avg7 x V‖ ^ 2 ≤ (9 / 7) * ((∑ i, ‖x i‖ ^ 2) / 16) := by
  have hc : V.card = 7 := (mem_powersetCard.mp hV).2
  have hc' : Vᶜ.card = 9 := by rw [card_compl, hc, Fintype.card_fin]
  have he : (∑ i ∈ Vᶜ, x i) = - ∑ i ∈ V, x i :=
    eq_neg_of_add_eq_zero_left ((sum_compl_add_sum V x).trans h)
  have ha := norm_partial x V
  have hb := norm_partial x Vᶜ
  rw [hc, Nat.cast_ofNat] at ha
  rw [he, norm_neg, hc', Nat.cast_ofNat] at hb
  rw [avg7, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    ← sum_compl_add_sum V (fun i => ‖x i‖ ^ 2)]
  linarith only [ha, hb]

private theorem fourth (m z : E) {v : ℝ} (hz : ‖z‖ ^ 2 ≤ 9 / 7 * v) :
    ‖m + z‖ ^ 4 ≤ ‖m‖ ^ 4 + 4 * ‖m‖ ^ 2 * ⟪m, z⟫ +
        (10 * ‖m‖ ^ 2 + 18 / 7 * v) * ‖z‖ ^ 2 := by
  have h := real_inner_mul_inner_self_le m z
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  rw [show 4 = 2 * 2 by decide, pow_mul, norm_add_sq_real]
  linarith only [h, sq_nonneg (2 * ⟪m, z⟫ - ‖z‖ ^ 2), mul_le_mul_of_nonneg_right hz (sq_nonneg ‖z‖)]

private theorem fourth_centered (x : Fin 16 → E) (h : ∑ i, x i = 0) (m : E) :
    (𝔼 V ∈ samples, ‖m + avg7 x V‖ ^ 4) ≤
      (‖m‖ ^ 2 + 1 / 2 * ((∑ i, ‖x i‖ ^ 2) / 16)) ^ 2 := by
  let v := (∑ i, ‖x i‖ ^ 2) / 16
  have hv : 0 ≤ v := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  rw [expect_eq_sum_div_card, card_samples, Nat.cast_ofNat, div_le_iff₀ (by norm_num)]
  have ht := sum_le_sum (s := samples) fun V hV =>
      fourth m (avg7 x V) (center_bound x h V hV)
  refine ht.trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_samples, nsmul_eq_mul, Nat.cast_ofNat,
      ← mul_sum, ← mul_sum, center_linear x h m, center_quad x h]
  change 11440 * ‖m‖ ^ 4 + 4 * ‖m‖ ^ 2 * 0 +
    (10 * ‖m‖ ^ 2 + 18 / 7 * v) * (11440 * (3 / 35) * v) ≤ (‖m‖ ^ 2 + 1 / 2 * v) ^ 2 * 11440
  linarith only [mul_nonneg (sq_nonneg ‖m‖) hv, sq_nonneg v]

/-- The fourth moment of the average on a uniformly chosen seven-subset of sixteen
addresses. The quantity squared on the right is the sum of the squared norm of
the population mean and half the population variance. -/
theorem seven_set_fourth_moment (u : Fin 16 → E) :
    let m := (16 : ℝ)⁻¹ • ∑ i, u i
    let v := (𝔼 i, ‖u i - m‖ ^ 2)
    (𝔼 V ∈ powersetCard 7 (univ : Finset (Fin 16)),
      ‖(7 : ℝ)⁻¹ • (∑ i ∈ V, u i)‖ ^ 4) ≤ (‖m‖ ^ 2 + 1 / 2 * v) ^ 2 := by
  intro m v
  let x (i : Fin 16) := u i - m
  have h : ∑ i, x i = 0 := by
    simp only [x, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, m, smul_inv_smul₀ (by norm_num : (16 : ℝ) ≠ 0),
      sub_self]
  have hv : v = (∑ i, ‖x i‖ ^ 2) / 16 := by
    rw [show v = (𝔼 i, ‖x i‖ ^ 2) from rfl, expect_eq_sum_div_card, card_univ,
      Fintype.card_fin, Nat.cast_ofNat]
  rw [hv]
  refine le_trans ?_ (fourth_centered x h m)
  refine expect_le_expect fun V hV => le_of_eq ?_
  have hc := (mem_powersetCard.mp hV).2
  rw [avg7, show (∑ i ∈ V, x i) = (∑ i ∈ V, u i) - ∑ _i ∈ V, m from
      sum_sub_distrib u (fun _ => m),
      sum_const, hc, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_sub,
      inv_smul_smul₀ (by norm_num : (7 : ℝ) ≠ 0), add_sub_cancel]

end Cslib.Communication.Lifting.Seven
