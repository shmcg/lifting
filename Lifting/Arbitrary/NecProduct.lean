import Lifting.Balanced.Signed

/-!
If two one-letter laws differ, some Boolean test has a large gap on their
product laws. Taking the square root before tensoring gives a short proof:
the Hellinger affinity is strictly below one and multiplies under products.
-/
noncomputable section
namespace Arbitrary.Nec
open Finset
open scoped BigOperators
variable {X : Type} [Fintype X]

private lemma affinity_lt (P Q : X → ℝ) (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (hP1 : (𝔼 x, P x) = 1) (hQ1 : (𝔼 x, Q x) = 1) (hne : P ≠ Q) :
    (𝔼 x, √(P x) * √(Q x)) < 1 := by
  have h : (𝔼 x, (P x + Q x) / 2) = 1 := by
    rw [← expect_div, expect_add_distrib, hP1, hQ1]; norm_num
  rw [← h]
  refine expect_lt_expect (fun x _ => ?_) ?_
  · nlinarith only [sq_nonneg (√(P x) - √(Q x)), Real.sq_sqrt (hP x), Real.sq_sqrt (hQ x)]
  · obtain ⟨x,hx⟩ : ∃ x, P x ≠ Q x := by
      by_contra! he
      exact hne (funext he)
    have hr : √(P x) ≠ √(Q x) := mt (Real.sqrt_inj (hP x) (hQ x)).mp hx
    refine ⟨x,mem_univ _,?_⟩
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hr), Real.sq_sqrt (hP x), Real.sq_sqrt (hQ x)]

private lemma test_ge (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x - √x * √y ≤ (if y ≤ x then (1:ℝ) else 0) * x - (if y ≤ x then (1:ℝ) else 0) * y := by
  split
  · rename_i h
    nlinarith only [mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg y),
        Real.mul_self_sqrt hy]
  · rename_i h
    nlinarith only [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_not_ge h)) (Real.sqrt_nonneg x),
        Real.mul_self_sqrt hx]

theorem marginal_eq (P Q : X → ℝ) (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (hP1 : (𝔼 x, P x) = 1) (hQ1 : (𝔼 x, Q x) = 1)
    (h : ∀ (n : ℕ) (u : (Fin n → X) → ℝ), (∀ x, u x = 0 ∨ u x = 1) →
      |(𝔼 x, u x * ∏ i, P (x i)) - (𝔼 x, u x * ∏ i, Q (x i))| ≤ 1/8) :
    P = Q := by
  by_contra hne
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/2)
    (affinity_lt P Q hP hQ hP1 hQ1 hne)
  let p := fun x : Fin n → X => ∏ i, P (x i)
  let q := fun x : Fin n → X => ∏ i, Q (x i)
  let u := fun x => if q x ≤ p x then (1:ℝ) else 0
  have hp : (𝔼 x, p x) = 1 := by
    unfold p
    rw [Balanced.Signed.tensorMean (fun _ => P)]
    simp [hP1]
  have ha : (𝔼 x, √(p x) * √(q x)) < 1/2 := by
    have hs (x : Fin n → X) :
        √(p x) * √(q x) = ∏ i, √(P (x i)) * √(Q (x i)) := by
      unfold p q
      rw [Real.sqrt_prod _ (fun i _ => hP (x i)), Real.sqrt_prod _ (fun i _ => hQ (x i)),
        prod_mul_distrib]
    simp_rw [hs]
    rw [Balanced.Signed.tensorMean (fun _ x => √(P x) * √(Q x))]
    simpa using hn
  have hl : (𝔼 x, (p x - √(p x) * √(q x))) ≤ (𝔼 x, (u x * p x - u x * q x)) := by
    exact expect_le_expect fun x _ =>
      test_ge _ _ (prod_nonneg fun i _ => hP (x i)) (prod_nonneg fun i _ => hQ (x i))
  rw [expect_sub_distrib, expect_sub_distrib, hp] at hl
  have hu : |(𝔼 x, u x * p x) - (𝔼 x, u x * q x)| ≤ 1/8 :=
    h n u (fun x => by unfold u; split <;> simp)
  linarith only [ha, hl, (abs_le.mp hu).2]

end Arbitrary.Nec

