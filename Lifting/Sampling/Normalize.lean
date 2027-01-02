import Lifting.Sparse.Joint
import Lifting.Sampling.Law

/-!
# Normalizing a sparse sum of squares

A constant square supplies a mass deficit. If the mass exceeds one,
rescaling loses at most the excess in overlap with any target.
-/
noncomputable section
namespace Arbitrary.Sampling
open Finset
open Balanced (Word chi)
open Balanced.Swap (Masks)
open Balanced.Positive (orth)
open Arbitrary.Sparse
open scoped BigOperators

variable {n d m : ℕ} {h : Word n → ℝ}

lemma joint_nn (hh : JointSOS d m h) (z : Word n) : 0 ≤ h z := by
  obtain ⟨_, _, _, _, _, _, _, he⟩ := hh
  rw [he]
  exact sum_nonneg fun _ _ => sq_nonneg _

private lemma joint_rescale (hh : JointSOS (d+1) m h) {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) :
    JointSOS (d+1) (m+1) (fun z => h z / t + b / t) := by
  obtain ⟨U, J, _, p, hc, hd, hs, he⟩ := hh
  refine ⟨insert ∅ U, J ⊕ Unit, inferInstance,
    Sum.elim (fun j z => √(t⁻¹) * p j z) (fun _ z => √(b / t) * chi ∅ z),
    (card_insert_le _ _).trans (by omega), ?_, ?_, ?_⟩
  · rintro (j|_)
    · exact .smul _ (hd j)
    · exact .smul _ (walsh_degree (by simp))
  · rintro (j|_) s hsu
    · have h' : s ∉ U := fun h => hsu (mem_insert_of_mem h)
      simp only [Sum.elim_inl, fourier_scalar, hs j s h', mul_zero]
    · have h' : (∅ : Masks n) ≠ s := fun h => hsu (by simp [h])
      simp only [Sum.elim_inr, fourier_scalar, orth, ite_eq_right h', mul_zero]
  · intro z
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_unique, mul_pow, walsh_sq, mul_one, Real.sq_sqrt (inv_nonneg.mpr ht.le),
      Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ht.le) hb), ← Finset.mul_sum, ← he, div_eq_inv_mul]

/-- Normalize while spending one extra character and twice the L¹ error. -/
theorem normalize (ν p f : Word n → ℝ) (hν : Law ν) (hf : (∑ z, ν z * f z) ≤ 1)
    (hh : JointSOS (d+1) m h) {δ : ℝ} (hδ : 0 ≤ δ)
    (he : (∑ z, ν z * |f z - h z|) ≤ δ) :
    ∃ g, JointSOS (d+1) (m+1) g ∧ (∑ z, ν z * g z) = 1 ∧
      tv p (fun z => ν z * g z) ≤ tv p (fun z => ν z * f z) + 2*δ := by
  let M := ∑ z, ν z * h z
  let t := max 1 M
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hb : 0 ≤ t - M := sub_nonneg.mpr (le_max_right _ _)
  have ht' : t ≤ 1 + δ := by
    refine max_le (le_add_of_nonneg_right hδ) ?_
    calc
      M ≤ ∑ z, ν z * (f z + |f z - h z|) := by
        refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hν.1 z)
        linarith only [neg_le_abs (f z - h z)]
      _ ≤ _ := by
        simp only [mul_add, sum_add_distrib]
        exact add_le_add hf he
  let g z := h z / t + (t - M) / t
  have hg : JointSOS (d+1) (m+1) g := joint_rescale hh ht hb
  have hg1 : (∑ z, ν z * g z) = 1 := by
    simp only [g, mul_add, ← mul_div_assoc, sum_add_distrib, ← sum_div, ← sum_mul,
      hν.2, one_mul]
    change M / t + (t - M) / t = 1
    rw [← add_div, add_sub_cancel, div_self ht.ne']
  refine ⟨g, hg, hg1, ?_⟩
  have hov (z : Word n) : min (p z) (ν z * f z) ≤ min (p z) (ν z * g z) +
      ν z * |f z - h z| + (ν z * g z) * (t - 1) := by
    have e0 := mul_nonneg (hν.1 z) (abs_nonneg (f z - h z))
    have e1 := mul_nonneg (mul_nonneg (hν.1 z) (joint_nn hg z)) (sub_nonneg.mpr ht1)
    have e2 : h z ≤ t * g z := by
      unfold g
      rw [mul_add, mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ ht.ne']
      exact le_add_of_nonneg_right hb
    have e3 : f z ≤ t * g z + |f z - h z| := by
      linarith only [le_abs_self (f z - h z), e2]
    rw [add_assoc, min_add]
    exact le_min (le_add_of_le_of_nonneg (min_le_left _ _) (add_nonneg e0 e1))
      ((min_le_right _ _).trans (by linarith only [mul_le_mul_of_nonneg_left e3 (hν.1 z)]))
  have hs := sum_le_sum (s := univ) fun z _ => hov z
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, hg1, one_mul] at hs
  unfold tv
  linarith only [hs, he, ht']

end Arbitrary.Sampling
