module

public import Lifting.FourBit.Signed.Selector
public import Lifting.FourBit.Signed.TwoTests

/-! # Two moments for the selector on nine addresses

Pad the alphabets with unused coordinates to get a square frame. After
transposing the selector, its active rows extract the nine singleton Walsh
coefficients. Parseval gives gain three for the common recovery theorem.
-/

@[expose] public section
noncomputable section
namespace FourBit.Signed
open Finset
open scoped BigOperators
variable {n : ℕ}

namespace Nine

private abbrev A := (Fin 9 → Bool) × (Fin 9 × Bool)
private abbrev W (n : ℕ) := Fin n → A

private def output (x y : W n) : Mask n :=
  selWord (fun i => (y i).1) (fun i => (x i).2)

private lemma entry (x : Fin 9 → Bool) (b : Fin 9 × Bool) :
    Balanced.sgn (sel x b) = -Balanced.sgn b.2 * Balanced.sgn (x b.1) := by
  unfold sel
  cases x b.1 <;> cases b.2 <;> norm_num [Balanced.sgn]

/-- Transpose the selector so that each row extracts a singleton Fourier coefficient. -/
private def gadget : Balanced.Gadget A A where
  g a b := Balanced.sgn (sel b.1 a.2)
  sign a b := by cases sel b.1 a.2 <;> simp [Balanced.sgn]
  row a := by
    rw [← univ_product_univ, expect_product]
    simp only [entry, Fintype.expect_const, ← mul_expect]
    have h := Balanced.Swap.fourier_shift (fun _ => 1) {a.2.1} (fun _ => true)
    simp [Balanced.fourier, Balanced.chi, Balanced.sgn] at h
    unfold Balanced.sgn
    rw [show (𝔼 x : Fin 9 → Bool, if x a.2.1 then (-1:ℝ) else 1) = 0 by linarith, mul_zero]
  col b := by
    rw [← univ_product_univ, expect_product]
    simp only [Fintype.expect_const]
    rw [← univ_product_univ, expect_product]
    simp only [entry, ← expect_mul]
    have h : (𝔼 t : Bool, -Balanced.sgn t) = 0 := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
      norm_num [Balanced.sgn]
    simp only [h, zero_mul, Fintype.expect_const]

private theorem spectral : Balanced.Spectral gadget 3 := by
  intro v
  let w (x : Fin 9 → Bool) := 𝔼 t, v (x,t)
  have active (a : A) : (3 * 𝔼 b, gadget.g a b * v b)^2 =
      9 * (Balanced.fourier w {a.2.1})^2 := by
    have h : (𝔼 b, gadget.g a b * v b) = -Balanced.sgn a.2.2 * Balanced.fourier w {a.2.1} := by
      rw [← univ_product_univ, expect_product, Balanced.fourier, mul_expect]
      refine expect_congr rfl fun x _ => ?_
      simp only [gadget, entry, ← mul_expect, Balanced.chi, prod_singleton, w]
      ring
    rw [h, mul_pow, mul_pow, neg_sq]
    cases he : a.2.2 <;> norm_num [Balanced.sgn]
  have cost : (𝔼 a, (3 * 𝔼 b, gadget.g a b * v b)^2) =
      ∑ i, (Balanced.fourier w {i})^2 := by
    simp_rw [active]
    rw [← univ_product_univ, expect_product]
    simp only [Fintype.expect_const]
    rw [← univ_product_univ, expect_product]
    simp only [Fintype.expect_const, ← mul_expect]
    norm_num [Fintype.expect_eq_sum_div_card]
    ring
  have mean : (𝔼 b, v b) = Balanced.fourier w ∅ := by
    rw [← univ_product_univ, expect_product]
    simp [Balanced.fourier, Balanced.chi, w]
  rw [mean, cost]
  refine le_trans ?_ (le_trans (Balanced.Swap.parseval w).le ?_)
  · let S := (univ : Finset (Fin 9)).image (fun i => ({i} : Finset (Fin 9)))
    have h := sum_le_sum_of_subset_of_nonneg
      (f := fun s => (Balanced.fourier w s)^2) (subset_univ (insert ∅ S))
      (fun _ _ _ => sq_nonneg _)
    rw [sum_insert (by simp [S])] at h
    unfold S at h
    rwa [sum_image (by simp [Set.InjOn])] at h
  · rw [← univ_product_univ, expect_product]
    refine expect_le_expect fun x _ => ?_
    simpa [w] using expect_mul_sq_le_sq_mul_sq univ (fun t => v (x,t)) (fun _ => 1)

end Nine

open Nine

/-- Every matrix strictly realizing a nonempty partial sign function lifted
by a nine-address selector yields two functions of weighted mass at most one.
The gain is three in each active coordinate. -/
theorem ninePair (f : Mask n → ℝ) (hf : ∀ z, f z ≠ 0 → f z = 1 ∨ f z = -1)
    (hne : ∃ z, f z ≠ 0) (M : Matrix (Fin n → Fin 9 → Bool) (Fin n → Fin 9 × Bool) ℝ)
    (h : ∀ x y, f (selWord x y) ≠ 0 → 0 < f (selWord x y) * M x y) :
    ∃ P Q : Mask n → ℝ, weightedMass 3 P ≤ 1 ∧ weightedMass 3 Q ≤ 1 ∧
      (1 ≤ (M.rank : ℝ) * 𝔼 z, Q z) ∧
      (∀ z, 0 ≤ Q z) ∧ ∀ z, f z ≠ 0 → Q z ≤ f z * P z := by
  obtain ⟨z,hz⟩ := hne
  let x : Fin n → Fin 9 → Bool := fun i _ => z i
  let y : Fin n → Fin 9 × Bool := fun _ => (0,true)
  have he : selWord x y = z := by
    funext i
    simp [selWord, sel, x, y]
  have hm : M.transpose ≠ 0 := by
    intro hzero
    have h' := h x y (he.symm ▸ hz)
    change 0 < f (selWord x y) * M.transpose y x at h'
    rw [hzero] at h'
    simp at h'
  obtain ⟨hn,U,hu⟩ := represent M.transpose hm
    (fun a : W n => fun i => (a i).2) (fun b : W n => fun i => (b i).1)
  have hs (a b : W n) (h0 : f (output a b) ≠ 0) :
      0 < f (output a b) * score U a b := by
    rw [← hu]
    exact h _ _ h0
  simpa only [Fintype.card_fin, Matrix.rank_transpose] using
    framePair (by norm_num) spectral (fun a b => sel b.1 a.2) (fun _ _ => rfl) f hf U hs

end FourBit.Signed
