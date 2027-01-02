import Lifting.Balanced.SOSGram

/-!
# Empirical approximation of a convex mixture

At each step, select a summand whose centered error has nonpositive
inner product with the accumulated error. Thus the squared error of the
unnormalized sum increases by at most the squared range at each step.
-/

noncomputable section
namespace Arbitrary.Sparse
open Finset

variable {Ω J : Type} [Fintype Ω] [Fintype J]

private lemma empirical_choice (a : J → ℝ) (ha : ∀ i, 0 ≤ a i) (ha1 : ∑ i, a i = 1)
    (g : J → Ω → ℝ) (hg : ∀ z, ∑ i, a i * g i z = 0) (v : Ω → ℝ) :
    ∃ i, (∑ z, v z * g i z) ≤ 0 := by
  have he : (∑ i, a i * ∑ z, v z * g i z) = 0 := by
    simp only [mul_sum, mul_left_comm (a _) (v _)]
    rw [sum_comm]
    simp only [← mul_sum, hg, mul_zero, sum_const_zero]
  by_contra! h
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero (ha1 ▸ one_ne_zero :
      (∑ i, a i) ≠ 0)
  exact (ne_of_gt (sum_pos' (fun j _ => mul_nonneg (ha j) (h j).le)
    ⟨i, hi, mul_pos (lt_of_le_of_ne (ha i) hne.symm) (h i)⟩)) he

private lemma empirical_centered (ν : Ω → ℝ) (hν : ∀ z, 0 ≤ ν z) (hν1 : ∑ z, ν z = 1)
    (a : J → ℝ) (ha : ∀ i, 0 ≤ a i) (ha1 : ∑ i, a i = 1)
    (g : J → Ω → ℝ) (hg : ∀ z, ∑ i, a i * g i z = 0)
    {B : ℝ} (hb : ∀ i z, (g i z)^2 ≤ B^2) (k : ℕ) :
    ∃ u : Fin k → J, (∑ z, ν z * (∑ t, g (u t) z)^2) ≤ (k : ℝ) * B^2 := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    let v := fun z => ∑ t, g (u t) z
    obtain ⟨i, hi⟩ := empirical_choice a ha ha1 g hg (fun z => ν z * (2 * v z))
    refine ⟨Fin.cons i u, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.cast_succ]
    calc
      _ = (∑ z, ν z * (v z)^2) + (∑ z, ν z * (2 * v z) * g i z) +
          (∑ z, ν z * (g i z)^2) := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun z _ => ?_
        unfold v
        ring
      _ ≤ (k : ℝ) * B^2 + 0 + (∑ z, ν z * B^2) :=
        add_le_add (add_le_add hu hi)
          (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hb i z) (hν z))
      _ = _ := by rw [← sum_mul, hν1, add_mul, add_zero]

private lemma empirical_cs (ν : Ω → ℝ) (hν : ∀ z, 0 ≤ ν z) (hν1 : ∑ z, ν z = 1)
    (v : Ω → ℝ) : (∑ z, ν z * |v z|)^2 ≤ ∑ z, ν z * (v z)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun z => √(ν z)) (fun z => √(ν z) * |v z|)
  simpa only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hν _), sq_abs, hν1, one_mul] using h

/-- An equal-weight average of k terms approximates the mixture in weighted ℓ₁. -/
theorem empirical (ν : Ω → ℝ) (hν : ∀ z, 0 ≤ ν z) (hν1 : ∑ z, ν z = 1)
    (a : J → ℝ) (ha : ∀ i, 0 ≤ a i) (ha1 : ∑ i, a i = 1)
    (f : J → Ω → ℝ) {B : ℝ} (hB : 0 ≤ B) (h0 : ∀ i z, 0 ≤ f i z)
    (hf : ∀ i z, f i z ≤ B) (k : ℕ) (hk : 1 ≤ k) :
    ∃ u : Fin k → J, (∑ z, ν z * |(∑ i, a i * f i z) - (∑ t, f (u t) z) / (k:ℝ)|)
      ≤ B / Real.sqrt k := by
  let m := fun z => ∑ i, a i * f i z
  let g := fun i z => m z - f i z
  have hg (z : Ω) : ∑ i, a i * g i z = 0 := by
    simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, ha1, one_mul]
    exact sub_self _
  have hb (i : J) (z : Ω) : (g i z)^2 ≤ B^2 := by
    have hm : m z ≤ B := calc
      _ ≤ ∑ j, a j * B :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hf j z) (ha j)
      _ = B := by rw [← sum_mul, ha1, one_mul]
    rw [sq_le_sq, abs_of_nonneg hB, abs_sub_le_iff]
    exact ⟨(sub_le_self _ (h0 i z)).trans hm, (sub_le_self _
      (sum_nonneg fun j _ => mul_nonneg (ha j) (h0 j z))).trans (hf i z)⟩
  obtain ⟨u, hu⟩ := empirical_centered ν hν hν1 a ha ha1 g hg hb k
  refine ⟨u, ?_⟩
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  have he (z : Ω) : (∑ i, a i * f i z) - (∑ t, f (u t) z) / (k:ℝ) =
      (∑ t, g (u t) z) / (k:ℝ) := by
    simp only [g, m, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ _ hk'.ne']
  simp_rw [he, abs_div, abs_of_pos hk', ← mul_div_assoc]
  rw [← sum_div]
  apply le_of_sq_le_sq _ (div_nonneg hB (Real.sqrt_nonneg _))
  rw [div_pow, div_pow, Real.sq_sqrt hk'.le]
  apply (div_le_div_of_nonneg_right
    ((empirical_cs ν hν hν1 (fun z => ∑ t, g (u t) z)).trans hu) (sq_nonneg _)).trans
  rw [sq (k : ℝ), mul_div_mul_left _ _ hk'.ne']

end Arbitrary.Sparse
