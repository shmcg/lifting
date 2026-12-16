/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Base

/-!
The exponential sampler and its quadratic stability estimate.  We keep the
partition-function correction until summing over the message alphabet.
-/
@[expose] public section

noncomputable section
namespace UAM
open Real Finset

variable {M : Type*} [Fintype M]

def softmax (a : M → ℝ) (i : M) : ℝ := exp (a i) / (∑ j, exp (a j))

variable [Nonempty M]

theorem softmax_Z_pos (a : M → ℝ) : 0 < ∑ j, exp (a j) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem softmax_pos (a : M → ℝ) (i : M) : 0 < softmax a i :=
  div_pos (Real.exp_pos _) (softmax_Z_pos a)

theorem softmax_nonneg (a : M → ℝ) (i : M) : 0 ≤ softmax a i :=
  (softmax_pos a i).le

theorem sum_softmax (a : M → ℝ) : (∑ i, softmax a i) = 1 := by
  unfold softmax
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, div_self (softmax_Z_pos a).ne']

theorem log_softmax (a : M → ℝ) (i : M) :
    Real.log (softmax a i) = a i - Real.log (∑ j, exp (a j)) := by
  unfold softmax
  rw [Real.log_div (Real.exp_pos _).ne' (softmax_Z_pos a).ne', Real.log_exp]

/- Pointwise likelihood-ratio estimate, using one summand in the denominator. -/
omit [Nonempty M] in
theorem softmax_ratio (a : M → ℝ) (i j : M) :
    softmax a i ≤ exp (a i - a j) := by
  rw [softmax, Real.exp_sub]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
    (Finset.single_le_sum (f := fun k => exp (a k))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j))

omit [Nonempty M] in
theorem softmax_bad (score : M → ℝ) {b : ℝ} (hb : 0 ≤ b) (i j : M)
    (h : score j + 0.04 ≤ score i) :
    softmax (fun t => -500 * b * score t) i ≤ Real.exp (-20 * b) := by
  refine (softmax_ratio _ _ j).trans (Real.exp_le_exp.mpr ?_)
  nlinarith only [mul_le_mul_of_nonneg_left h hb]

omit [Nonempty M] in
theorem softmax_bad_sum (score : M → ℝ) {b : ℝ} (hb : 0 ≤ b) (j : M) :
    (∑ i, if score j + 0.04 < score i then softmax (fun t => -500 * b * score t) i
      else 0) ≤ Fintype.card M * Real.exp (-20 * b) := by
  calc
    _ ≤ ∑ _i : M, Real.exp (-20 * b) := by
      apply Finset.sum_le_sum
      intro i _
      split
      · next h => exact softmax_bad score hb i j h.le
      · exact (Real.exp_pos _).le
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem tri_log_ordered {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h : q ≤ p) :
    tri p q ≤ (p-q) * (Real.log p - Real.log q) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at hlog
  have ha : (p-q) / p ≤ Real.log p - Real.log q := by
    rw [sub_div, div_self hp.ne']
    linarith only [hlog]
  calc
    tri p q = (p-q) * ((p-q) / (p+q)) := by rw [tri, pow_two, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_left (sub_nonneg.mpr h) hp (le_add_of_nonneg_right hq.le)).trans ha)
      (sub_nonneg.mpr h)

private theorem tri_log {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    tri p q ≤ (p-q) * (Real.log p - Real.log q) := by
  rcases le_total q p with h|h
  · exact tri_log_ordered hp hq h
  · rw [show tri p q = tri q p by unfold tri; rw [add_comm p, sub_sq_comm]]
    convert tri_log_ordered hq hp h using 1
    ring

private theorem tri_young {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (z : ℝ) :
    2 * (p-q) * z ≤ tri p q + (p+q)*z^2 := by
  have hpq := add_pos hp hq
  rw [tri, ← sub_le_iff_le_add, le_div_iff₀ hpq]
  nlinarith only [sq_nonneg ((p-q)-(p+q)*z)]

/-- The normalizer shift cancels between endpoints. -/
theorem softmax_tri_sharp (a b : M → ℝ) :
    (∑ i, tri (softmax a i) (softmax b i)) ≤
      ∑ i, (softmax a i + softmax b i) * (a i - b i)^2 := by
  let C := 2 * (Real.log (∑ j, exp (b j)) - Real.log (∑ j, exp (a j)))
  calc
    _ ≤ ∑ i, ((softmax a i + softmax b i) * (a i - b i)^2
          + (softmax a i - softmax b i) * C) := by
      apply Finset.sum_le_sum
      intro i _
      have h := tri_log (softmax_pos a i) (softmax_pos b i)
      rw [log_softmax, log_softmax] at h
      have h' := tri_young (softmax_pos a i) (softmax_pos b i) (a i - b i)
      dsimp only [C]
      linarith only [h, h']
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
        sum_softmax, sum_softmax, sub_self, zero_mul, add_zero]

theorem softmax_tri (a b : M → ℝ) :
    (∑ i, tri (softmax a i) (softmax b i)) ≤
      4 * ∑ i, (softmax a i + softmax b i) * (a i - b i)^2 := by
  refine (softmax_tri_sharp a b).trans (le_mul_of_one_le_left ?_ (by norm_num))
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (add_nonneg (softmax_nonneg _ _) (softmax_nonneg _ _)) (sq_nonneg _)

end UAM
