module

public import Lifting.FourBit.Signed.Signed
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Products of distances from Hamming layers

Under the uniform measure on the cube, weighting by the number of true bits
amounts to forcing one true bit and averaging over the remaining bits.
This gives a sharp bound on a product of distances from distinct integer knots.
-/

@[expose] public section

noncomputable section
namespace FourBit.Signed

open Finset
open scoped BigOperators

variable {n : ℕ}

theorem weight_mask (s : Finset (Fin n)) :
    weight ((Balanced.Signed.mask n).symm s) = s.card :=
  congrArg Finset.card ((Balanced.Signed.mask n).apply_symm_apply s)

theorem word_of_weight {t : ℕ} (ht : t ≤ n) : ∃ z : Mask n, weight z = t := by
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq
    (show t ≤ (univ : Finset (Fin n)).card by simpa using ht)
  exact ⟨(Balanced.Signed.mask n).symm s, (weight_mask s).trans hs⟩

theorem weight_le (z : Mask n) : weight z ≤ n := by
  simpa [weight] using (card_filter_le (s := (univ : Finset (Fin n))) (p := fun i => z i = true))

theorem weight_eq_sum (z : Mask n) :
    weight z = ∑ i, if z i then 1 else 0 := by
  simp [weight]

@[simp] theorem weight_cons_true (z : Mask n) :
    weight (Fin.cons true z) = weight z + 1 := by
  simp only [weight_eq_sum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp [add_comm]

@[simp] theorem weight_cons_false (z : Mask n) :
    weight (Fin.cons false z) = weight z := by
  simp only [weight_eq_sum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp

theorem expect_weight_succ (n : ℕ) (h : ℕ → ℝ) :
    (𝔼 z : Mask (n + 1), h (weight z)) =
      ((𝔼 z : Mask n, h (weight z + 1)) + (𝔼 z : Mask n, h (weight z))) / 2 := by
  have hh : (𝔼 z : Mask (n+1), h (weight z)) =
      𝔼 b : Bool, 𝔼 z : Mask n, h (weight (Fin.cons b z)) := by
    rw [← expect_product', univ_product_univ]
    exact (Fintype.expect_equiv (Fin.consEquiv (fun _ => Bool)) _ _ (fun _ => rfl)).symm
  rw [hh, Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  simp

theorem size_bias_true (n : ℕ) (h : ℕ → ℝ) :
    (𝔼 z : Mask (n + 1), (weight z : ℝ) * h (weight z)) =
      ((n : ℝ) + 1) / 2 * 𝔼 z : Mask n, h (weight z + 1) := by
  induction n generalizing h with
  | zero =>
    rw [expect_weight_succ 0 (fun w => (w : ℝ) * h w)]
    simp [weight]
    ring
  | succ n ih =>
    rw [expect_weight_succ (n+1) (fun w => (w : ℝ) * h w)]
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, expect_add_distrib]
    rw [ih (fun w => h (w+1)), ih h, expect_weight_succ n (fun w => h (w+1))]
    ring

theorem size_bias_false (n : ℕ) (h : ℕ → ℝ) :
    (𝔼 z : Mask (n + 1), ((n : ℝ) + 1 - weight z) * h (weight z)) =
      ((n : ℝ) + 1) / 2 * 𝔼 z : Mask n, h (weight z) := by
  simp only [sub_mul, expect_sub_distrib, ← mul_expect]
  rw [size_bias_true, expect_weight_succ n h]
  ring


private def distProd (T : Finset ℕ) (w : ℕ) : ℝ := ∏ t ∈ T, |(w : ℝ) - (t : ℝ)|

private lemma dist_shift (T : Finset ℕ) (hp : ∀ t ∈ T, 0 < t) :
    (T.image Nat.pred).card = T.card ∧
      ∀ w, distProd T (w+1) = distProd (T.image Nat.pred) w := by
  have hinj : Set.InjOn Nat.pred (T : Set ℕ) := by
    intro i hi j hj h
    have := hp i hi
    have := hp j hj
    simp only [Nat.pred_eq_sub_one] at h
    omega
  refine ⟨card_image_of_injOn hinj, fun w => ?_⟩
  unfold distProd
  rw [prod_image hinj]
  refine prod_congr rfl fun t ht => ?_
  have he : (t : ℝ) = (t.pred : ℝ) + 1 := by exact_mod_cast (Nat.succ_pred_eq_of_pos (hp t ht)).symm
  rw [Nat.cast_add, Nat.cast_one, he, add_sub_add_right_eq_sub]

private lemma choose_knot (T : Finset ℕ) (hne : T.Nonempty) (ht : ∀ t ∈ T, t ≤ n+1) :
    ∃ t ∈ T, (∀ i ∈ T.erase t, 0 < i) ∧ (t ≠ 0 → ∀ i ∈ T.erase t, i ≤ n) := by
  by_cases hz : 0 ∈ T
  · refine ⟨0, hz, fun i hi => Nat.pos_of_ne_zero (mem_erase.mp hi).1, by simp⟩
  have hp (t i : ℕ) (hi : i ∈ T.erase t) : 0 < i := by
    have h := (mem_erase.mp hi).2
    exact Nat.pos_of_ne_zero (by rintro rfl; exact hz h)
  by_cases hend : n + 1 ∈ T
  · refine ⟨n+1, hend, hp _, fun _ i hi => ?_⟩
    obtain ⟨hne', hi'⟩ := mem_erase.mp hi
    have := ht i hi'
    omega
  obtain ⟨t, hmem⟩ := hne
  refine ⟨t, hmem, hp _, fun _ i hi => ?_⟩
  have h := (mem_erase.mp hi).2
  have he : i ≠ n + 1 := by rintro rfl; exact hend h
  have := ht i h
  omega

private lemma convex_dist {N w t : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t)
    (hw' : w ≤ N) (ht' : t ≤ N) :
    N * |w - t| ≤ (N - t) * w + t * (N - w) := by
  rcases le_total t w with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hw')]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg hw (sub_nonneg.mpr ht')]

/-- Under the uniform measure the product of distances from distinct Hamming
layers has expectation at most the corresponding falling factorial divided
by two to the number of layers. This includes the full set of layers. -/
theorem distances (T : Finset ℕ) (ht : ∀ t ∈ T, t ≤ n) :
    (𝔼 z : Mask n, ∏ t ∈ T, |(weight z : ℝ) - (t : ℝ)|) ≤
      (n.descFactorial T.card : ℝ) / 2 ^ T.card := by
  change (𝔼 z : Mask n, distProd T (weight z)) ≤ _
  induction n generalizing T with
  | zero =>
    rcases T.eq_empty_or_nonempty with he|hne
    · simp [he, distProd]
    obtain ⟨i, hi⟩ := hne
    have hzero : i = 0 := Nat.eq_zero_of_le_zero (ht i hi)
    subst i
    have hh (z : Mask 0) : distProd T (weight z) = 0 := by
      apply prod_eq_zero hi
      simp [weight]
    simp only [hh, Fintype.expect_const]
    positivity
  | succ n ih =>
    rcases T.eq_empty_or_nonempty with he|hne
    · simp [he, distProd]
    obtain ⟨t, htT, hpos, hmax⟩ := choose_knot T hne ht
    let S := T.erase t
    let D := (n.descFactorial S.card : ℝ) / 2 ^ S.card
    let N : ℝ := n + 1
    have hN : 0 < N := by unfold N; positivity
    have htN : (t : ℝ) ≤ N := by unfold N; exact_mod_cast ht t htT
    have hshift : (𝔼 z : Mask n, distProd S (weight z + 1)) ≤ D := by
      obtain ⟨hc, he⟩ := dist_shift S hpos
      simp_rw [he]
      unfold D
      rw [← hc]
      apply ih
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      have := ht i (mem_erase.mp hi).2
      rw [Nat.pred_eq_sub_one]
      omega
    have hrest : (t : ℝ) * (𝔼 z : Mask n, distProd S (weight z)) ≤ t * D := by
      by_cases hz : t = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_left (ih S (hmax hz)) (by positivity)
    have prod_step (w : ℕ) : distProd T w = |(w : ℝ) - t| * distProd S w := by
      exact (mul_prod_erase T (fun i => |(w : ℝ) - i|) htT).symm
    have hc : T.card = S.card + 1 := (card_erase_add_one htT).symm
    have hr : ((n + 1).descFactorial T.card : ℝ) / 2 ^ T.card = N / 2 * D := by
      unfold N D
      rw [hc, Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    rw [hr]
    apply le_of_mul_le_mul_left _ hN
    calc
      _ = 𝔼 z : Mask (n+1), N * distProd T (weight z) := mul_expect _ _ _
      _ ≤ 𝔼 z : Mask (n+1),
          ((N-t) * ((weight z : ℝ) * distProd S (weight z)) +
          t * ((N-weight z) * distProd S (weight z))) := by
        refine expect_le_expect fun z _ => ?_
        have hw : (weight z : ℝ) ≤ N := by unfold N; exact_mod_cast weight_le z
        rw [prod_step, ← mul_assoc, ← mul_assoc (N-t), ← mul_assoc (t : ℝ), ← add_mul]
        apply mul_le_mul_of_nonneg_right (convex_dist (by positivity) (by positivity) hw htN)
        exact prod_nonneg fun _ _ => abs_nonneg _
      _ = N / 2 * ((N-t) * (𝔼 z : Mask n, distProd S (weight z + 1)) +
          t * (𝔼 z : Mask n, distProd S (weight z))) := by
        rw [expect_add_distrib, ← mul_expect, ← mul_expect, size_bias_true,
          size_bias_false n (distProd S)]
        unfold N
        ring
      _ ≤ N / 2 * ((N-t) * D + t * D) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hshift (sub_nonneg.mpr htN)) hrest)
          (by positivity)
      _ = _ := by ring

end FourBit.Signed
