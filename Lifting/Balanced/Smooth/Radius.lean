module

public import Lifting.Balanced.Smooth.Projection

@[expose] public section

/-! Radial rescaling within the weighted Frobenius ball preserves the degree
constraint and cannot increase the error against the original frame. -/

noncomputable section
namespace SmoothLift.Radius
open Matrix Finset Projection

lemma scale {J ι : Type*} [Fintype J] [Fintype ι] (A : Matrix J ι ℝ) (c : ℝ) :
    frobSq (c • A) = c^2 * frobSq A := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma radial {J ι : Type*} [Fintype J] [Fintype ι] (A B : Matrix J ι ℝ) (c : ℝ) :
    frobSq (A - c • B) =
    c * frobSq (A - B) + (1-c)*(frobSq A - c * frobSq B) := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Finset.mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem adjust {n d : ℕ} {X J ι : Type*} [Fintype X] [Fintype J] [Fintype ι]
    (p : (Fin n → X) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (F L : (Fin n → X) → Matrix J ι ℝ)
    (hL : ∀ j u, DegreeLT d (fun x => L x j u)) :
    ∃ G : (Fin n → X) → Matrix J ι ℝ, (∀ j u, DegreeLT d (fun x => G x j u)) ∧
      (∑ x, p x * frobSq (G x) ≤ ∑ x, p x * frobSq (F x)) ∧
      ∑ x, p x * frobSq (F x - G x) ≤ ∑ x, p x * frobSq (F x - L x) := by
  let a := ∑ x, p x * frobSq (F x)
  let b := ∑ x, p x * frobSq (L x)
  by_cases h : b ≤ a
  · exact ⟨L,hL,h,le_rfl⟩
  have ha : 0 ≤ a := sum_nonneg fun x _ => mul_nonneg (hp x) (frobSq_nonneg _)
  have hb := ha.trans_lt (lt_of_not_ge h)
  let c := a/b
  have hc : c ≤ 1 := (div_le_one hb).mpr (lt_of_not_ge h).le
  have he : c * b = a := div_mul_cancel₀ _ hb.ne'
  refine ⟨fun x => c • L x, (fun j u => .smul c (hL j u)), ?_, ?_⟩
  · simp_rw [scale, mul_left_comm (p _) (c^2), ← Finset.mul_sum]
    change c^2*b ≤ a
    rw [sq, mul_assoc, he]
    exact mul_le_of_le_one_left ha hc
  · have step (x : Fin n → X) :
        p x * frobSq (F x - c • L x) = c * (p x * frobSq (F x - L x)) +
          (1-c) * (p x * frobSq (F x) - c * (p x * frobSq (L x))) := by
      rw [radial]; ring
    simp_rw [step]
    rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_sub_distrib,
      ← Finset.mul_sum, he, sub_self, mul_zero, add_zero]
    exact mul_le_of_le_one_left
      (sum_nonneg fun x _ => mul_nonneg (hp x) (frobSq_nonneg _)) hc

end SmoothLift.Radius
