/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Model
public import Lifting.AM.UAM.Graph

/-!
# Paired proposals and multiplicative weights

Both players propose in every round. At an auxiliary split E we update
each candidate by the product of two factors, evaluated at its adjacency
to Alice's proposal and its *nonadjacency* to Bob's proposal. The factor
((1 + t)/2)^2 has both a convenient affine majorant and a small log loss.

All weights for a fixed history depend only on E. The actual split D
enters only in the averaging of scores and potentials.
-/

@[expose] public section

noncomputable section
namespace UAM
open Finset Real

variable {n c : ℕ}

def gain (u : ℝ) : ℝ := ((1+u)/2)^2

private lemma gain_pos {u : ℝ} (hu : 0 ≤ u) : 0 < gain u := by
  unfold gain
  positivity

private lemma gain_affine {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    gain u ≤ 1 - (3/4)*(1-u) := by
  unfold gain
  nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]

private lemma gain_log {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    2*(u-1) ≤ log (gain u) := by
  have h : 0 < (1+u)/2 := by linarith
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hh
  have hi : ((1+u)/2)⁻¹ ≤ 2-u := by
    rw [inv_eq_one_div, div_le_iff₀ h]
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]
  rw [gain, Real.log_pow]
  norm_num
  linarith

private lemma paired_affine {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    gain u * gain (1-v) ≤ 1 - (3/8)*(1-u+v) := by
  have hp := gain_affine hu.1 hu.2
  have hk := gain_affine (sub_nonneg.mpr hv.2) (sub_le_self (1:ℝ) hv.1)
  have h1 : gain u ≤ 1 := by linarith [hu.2]
  have h2 : gain (1-v) ≤ 1 := by linarith [hv.1]
  linarith [mul_le_of_le_one_right (gain_pos hu.1).le h2,
    mul_le_of_le_one_left (gain_pos (sub_nonneg.mpr hv.2)).le h1]

def wt (C : Cover n c) (E : W n) (k : Lab c) : List (Pair c) → ℝ
  | [] => 1
  | (i,j) :: h => wt C E k h * (gain (graph C i k E) * gain (1 - graph C j k E))

private lemma wt_pos (C : Cover n c) (E : W n) (k : Lab c) (h : List (Pair c)) :
    0 < wt C E k h := by
  induction h with
  | nil => simp [wt]
  | cons p h ih =>
    rcases p with ⟨i,j⟩
    exact mul_pos ih (mul_pos (gain_pos (graph_bound C i k E).1)
      (gain_pos (sub_nonneg.mpr (graph_bound C j k E).2)))

def totalWt (C : Cover n c) (E : W n) (h : List (Pair c)) : ℝ :=
  ∑ k, wt C E k h

private lemma wt_le_total (C : Cover n c) (E : W n) (k : Lab c) (h : List (Pair c)) :
    wt C E k h ≤ totalWt C E h :=
  single_le_sum (f := fun l => wt C E l h) (fun l _ => (wt_pos C E l h).le) (mem_univ k)

private lemma total_pos (C : Cover n c) (E : W n) (h : List (Pair c)) :
    0 < totalWt C E h :=
  (wt_pos C E (0 : Fin (2^c)) h).trans_le (wt_le_total C E _ h)

/-- Weighted degree at an auxiliary split, before taking the noise average. -/
def score (C : Cover n c) (h : List (Pair c)) (i : Lab c) (E : W n) : ℝ :=
  (∑ k, wt C E k h * graph C i k E) / totalWt C E h

lemma score_bound (C : Cover n c) (h : List (Pair c)) (i : Lab c) (E : W n) :
    0 ≤ score C h i E ∧ score C h i E ≤ 1 := by
  unfold score
  constructor
  · exact div_nonneg (sum_nonneg fun k _ =>
      mul_nonneg (wt_pos C E k h).le (graph_bound C i k E).1) (total_pos C E h).le
  · rw [div_le_iff₀ (total_pos C E h), one_mul]
    exact sum_le_sum fun k _ => mul_le_of_le_one_right
      (wt_pos C E k h).le (graph_bound C i k E).2

def gap (C : Cover n c) (h : List (Pair c)) (w : Lab c) (E : W n) : ℝ :=
  log (totalWt C E h) - log (wt C E w h)

/-- Expected log-ratio between total weight and the weight of a common witness. -/
def potential (C : Cover n c) (D : W n) (w : Lab c) (h : List (Pair c)) : ℝ :=
  smooth (tau c) D (gap C h w)

lemma potential_init (C : Cover n c) (D : W n) (w : Lab c) :
    potential C D w [] ≤ (c:ℝ) + 1 := by
  have he : gap C [] w = fun _ => (c:ℝ) * log 2 := by
    funext E
    simp [gap, totalWt, wt, Lab, Real.log_pow]
  rw [potential, he, smooth_const]
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    show (0:ℝ) ≤ c from Nat.cast_nonneg c]

private lemma tau_in (c : ℕ) : 0 ≤ tau c ∧ tau c ≤ 1 := by
  unfold tau
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    linarith [show (0:ℝ) ≤ c from Nat.cast_nonneg c]

lemma potential_nonneg (C : Cover n c) (D : W n) (w : Lab c) (h : List (Pair c)) :
    0 ≤ potential C D w h := by
  have hx : ∀ E, 0 ≤ gap C h w E := fun E =>
    sub_nonneg.mpr (Real.log_le_log (wt_pos C E w h) (wt_le_total C E w h))
  exact (smooth_const (tau c) D 0).symm.le.trans
    (smooth_mono (tau_in c).1 (tau_in c).2 D (f := fun _ => 0) hx)

private lemma total_ratio (C : Cover n c) (E : W n) (h : List (Pair c)) (i j : Lab c) :
    totalWt C E ((i,j)::h) / totalWt C E h ≤
      1 - (3/8)*(1-score C h i E + score C h j E) := by
  have hp := total_pos C E h
  have hsum := sum_le_sum (s := (univ : Finset (Lab c))) (fun k _ =>
    mul_le_mul_of_nonneg_left (paired_affine (graph_bound C i k E)
      (graph_bound C j k E)) (wt_pos C E k h).le)
  rw [div_le_iff₀ hp]
  apply hsum.trans
  unfold score
  field_simp
  unfold totalWt
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intros
  exact le_of_eq (by ring)

private lemma gap_step (C : Cover n c) (E : W n) (h : List (Pair c)) (i j w : Lab c) :
    gap C ((i,j)::h) w E - gap C h w E ≤
      -(3/8)*(1-score C h i E + score C h j E) +
      2*(1-graph C i w E+graph C j w E) := by
  have ht := Real.log_le_sub_one_of_pos
    (div_pos (total_pos C E ((i,j)::h)) (total_pos C E h))
  rw [Real.log_div (total_pos _ _ _).ne' (total_pos _ _ _).ne'] at ht
  have hi := graph_bound C i w E
  have hj := graph_bound C j w E
  unfold gap
  rw [wt, Real.log_mul (wt_pos C E w h).ne'
    (mul_pos (gain_pos hi.1) (gain_pos (sub_nonneg.mpr hj.2))).ne',
    Real.log_mul (gain_pos hi.1).ne' (gain_pos (sub_nonneg.mpr hj.2)).ne']
  linarith only [ht, total_ratio C E h i j, gain_log hi.1 hi.2,
    gain_log (sub_nonneg.mpr hj.2) (sub_le_self (1:ℝ) hj.1)]

lemma potential_drop {C : Cover n c} {D x y : W n} (hg : good C D x y)
    (h : List (Pair c)) (i j w : Lab c)
    (hi : i ≠ w) (hj : j ≠ w)
    (hai : C.A x i = true) (hbj : C.B y j = true)
    (haw : C.A x w = true) (hbw : C.B y w = true)
    (hsi : smooth (tau c) D (score C h i) ≤ smooth (tau c) D (score C h w) + 0.04)
    (hsj : 1 - smooth (tau c) D (score C h j) ≤ 1 - smooth (tau c) D (score C h w) + 0.04) :
    potential C D w ((i,j)::h) + 0.1 ≤ potential C D w h := by
  have hstep := smooth_mono (tau_in c).1 (tau_in c).2 D
    (fun E => gap_step C E h i j w)
  simp only [smooth_add, smooth_sub, smooth_mul, smooth_const] at hstep
  unfold potential
  linarith only [hstep, hg.left i w hi hai haw, hg.right j w hj hbj hbw, hsi, hsj]

end UAM
