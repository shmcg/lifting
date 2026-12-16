/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.Bounded.WeightDefs

/-!
# An exponential-weights potential with a fixed reserve

Every copy keeps a small amount of mass outside the candidates. It gives the
potential a floor and provides the slack needed to orient candidates whose
weights have become very small.
-/

@[expose] public noncomputable section
namespace UAM.Bounded
open Finset Real

private lemma pair_decay (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    exp (-(0.05 * (x+y))) ≤ 1 - 0.044 * (x+y) := by
  have h : 0 ≤ x+y := add_nonneg hx.1 hy.1
  have h' : x+y ≤ 2 := by linarith [hx.2, hy.2]
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith))
  nlinarith [mul_nonneg h (sub_nonneg.mpr h')]

private lemma small_exp : exp (-101) ≤ 0.001 := by
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  have hex : (51:ℝ) ≤ exp 50 := by linarith [add_one_le_exp (50:ℝ)]
  have h := mul_le_mul hex hex (by norm_num) (exp_pos _).le
  rw [← exp_add] at h
  linarith [h.trans (exp_le_exp.mpr (show (50:ℝ)+50 ≤ 101 by norm_num))]

private lemma reserve_estimate (b x : ℝ) (hb : 1 ≤ b) (hx : 0 ≤ x) (p : ℝ)
    (hp : p ≤ 1) (he : p ≤ exp (-201*b + x)) :
    p ≤ x / (200*b) + 0.001 := by
  have hpos : 0 < 200*b := by linarith
  by_cases h : x ≤ 100*b
  · have hh := he.trans (exp_le_exp.mpr (show -201*b+x ≤ -101 by linarith))
    linarith [hh.trans small_exp, div_nonneg hx hpos.le]
  by_cases h' : x ≤ 200*b
  · have hh := he.trans (exp_le_exp.mpr (show -201*b+x ≤ -1 by linarith))
    have h2 : exp (-1) ≤ 1/2 := by
      rw [exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])
    have h3 : 1/2 ≤ x/(200*b) := (le_div_iff₀ hpos).mpr (by linarith)
    linarith [hh.trans h2]
  · have h3 : 1 ≤ x/(200*b) := (le_div_iff₀ hpos).mpr (by linarith)
    linarith

variable {I : Type} [Fintype I] {b : ℕ}

omit [Fintype I] in
private lemma weight_pos (A B : I → ℝ) (i : I) : 0 < weight A B i := exp_pos _

private lemma reserve_le (b : ℕ) (A B : I → ℝ) :
    reserve b ≤ massSum b A B :=
  le_add_of_nonneg_right (sum_nonneg fun i _ => (weight_pos A B i).le)

private lemma massSum_pos (b : ℕ) (A B : I → ℝ) :
    0 < massSum b A B := lt_of_lt_of_le (exp_pos _) (reserve_le b A B)

theorem cost_lb (b : ℕ) (A B : I → ℝ) :
    -201 * (b:ℝ) ≤ cost b A B := by
  have h := log_le_log (show 0 < reserve b from exp_pos _) (reserve_le b A B)
  rwa [reserve, log_exp] at h

theorem cost_zero (hb : 1 ≤ b) (hc : Fintype.card I ≤ 2^b) :
    cost b (fun _ : I => 0) (fun _ => 0) ≤ (b:ℝ) + 1 := by
  have hc' : (Fintype.card I:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast hc
  have hδ : reserve b ≤ 1 := by
    unfold reserve
    rw [exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have h1 : (1:ℝ) ≤ 2^b :=
    (show (1:ℝ) ≤ 2^1 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hb)
  unfold cost
  refine (log_le_log (massSum_pos _ _ _) (show massSum b (fun _ : I => 0) (fun _ => 0)
    ≤ (2:ℝ)^(b+1) from ?_)).trans ?_
  · simp [massSum, weight, pow_succ]
    linarith
  · rw [Real.log_pow]
    push_cast
    have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_of_le_one_right (by positivity) h2

theorem wtScore_bound (b : ℕ) (A B p : I → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    0 ≤ wtScore b A B p ∧ wtScore b A B p ≤ 1 := by
  unfold wtScore
  constructor
  · exact div_nonneg (sum_nonneg fun i _ =>
      mul_nonneg (weight_pos A B i).le (hp i).1) (massSum_pos b A B).le
  · rw [div_le_iff₀ (massSum_pos b A B), one_mul]
    exact (sum_le_sum (s := univ) fun i _ =>
      mul_le_of_le_one_right (weight_pos A B i).le (hp i).2).trans
      (le_add_of_nonneg_left (show 0 ≤ reserve b from (exp_pos _).le))

private lemma ratio_bound (b : ℕ) (A B p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    massSum b (fun i => A i + 0.05 * p i) (fun i => B i + 0.05 * q i) /
      massSum b A B ≤ 1 - 0.044 * (wtScore b A B p + wtScore b A B q) := by
  have hw (i : I) :
      weight (fun i => A i + 0.05 * p i) (fun i => B i + 0.05 * q i) i ≤
      weight A B i - 0.044 * (weight A B i * p i + weight A B i * q i) := by
    have h := mul_le_mul_of_nonneg_left (pair_decay _ _ (hp i) (hq i)) (weight_pos A B i).le
    apply le_trans _ (h.trans (le_of_eq (by ring)))
    unfold weight
    rw [← exp_add]
    apply le_of_eq
    congr 1
    ring
  have hsum := sum_le_sum (s := univ) (fun i _ => hw i)
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib] at hsum
  rw [div_le_iff₀ (massSum_pos b A B)]
  apply (add_le_add_right hsum (reserve b)).trans
  apply le_of_eq
  rw [← add_sub_assoc]
  unfold wtScore
  rw [sub_mul, one_mul, mul_assoc, add_mul, div_mul_cancel₀ _ (massSum_pos _ _ _).ne',
    div_mul_cancel₀ _ (massSum_pos _ _ _).ne']
  rfl

theorem cost_drop (b : ℕ) (A B p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    cost b (fun i => A i + 0.05 * p i) (fun i => B i + 0.05 * q i) +
       0.044 * (wtScore b A B p + wtScore b A B q) ≤ cost b A B := by
  have h := ratio_bound b A B p q hp hq
  have hr := log_le_sub_one_of_pos
    (div_pos (massSum_pos b (fun i => A i + 0.05 * p i) (fun i => B i + 0.05 * q i))
      (massSum_pos b A B))
  rw [log_div (massSum_pos _ _ _).ne' (massSum_pos _ _ _).ne'] at hr
  unfold cost
  linarith only [h, hr]

private lemma slack (b : ℕ) (A B p : I → ℝ) :
    wtScore b A B p + wtScore b A B (fun i => 1 - p i) +
      reserve b / massSum b A B = 1 := by
  unfold wtScore
  simp only [mul_sub, mul_one, sum_sub_distrib, ← add_div]
  rw [add_sub_cancel, add_comm, div_eq_iff (massSum_pos b A B).ne', one_mul]
  rfl

private lemma reserve_bound (hb : 1 ≤ b) (A B : I → ℝ) (j : I)
    (ha : 0 ≤ A j) (hb' : 0 ≤ B j) :
    reserve b / massSum b A B ≤ (A j + B j)/(200*(b:ℝ)) + 0.001 := by
  have hj : weight A B j ≤ massSum b A B :=
    (single_le_sum (f := fun i => weight A B i)
      (fun i _ => (weight_pos A B i).le) (mem_univ j)).trans
      (le_add_of_nonneg_left (show 0 ≤ reserve b from (exp_pos _).le))
  apply reserve_estimate _ _ (by exact_mod_cast hb : (1:ℝ) ≤ b) (add_nonneg ha hb')
  · exact (div_le_iff₀ (massSum_pos b A B)).mpr (by simpa using reserve_le b A B)
  · refine (div_le_div_of_nonneg_left (show 0 ≤ reserve b from (exp_pos _).le)
      (weight_pos A B j) hj).trans ?_
    unfold reserve weight
    rw [← exp_sub, sub_neg_eq_add]

theorem orient_bounds (hb : 1 ≤ b) (A B p : I → ℝ) (j : I)
    (ha : 0 ≤ A j) (hb' : 0 ≤ B j) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    (0 ≤ orient b A B p j ∧ orient b A B p j ≤ 1) ∧
      orient b A B p j ≤ wtScore b A B p + B j/(200*(b:ℝ)) ∧
      1 - orient b A B p j ≤ wtScore b A B (fun i => 1 - p i) +
        A j/(200*(b:ℝ)) + 0.001 := by
  have hs := slack b A B p
  have hn := (wtScore_bound b A B (fun i => 1 - p i)
    (fun i => ⟨sub_nonneg.mpr (hp i).2, sub_le_self _ (hp i).1⟩)).1
  have hr := reserve_bound hb A B j ha hb'
  rw [add_div] at hr
  unfold orient
  refine ⟨⟨?_,?_⟩, ?_, ?_⟩
  · exact add_nonneg (wtScore_bound b A B p hp).1 (le_min
      (div_nonneg (show 0 ≤ reserve b from (exp_pos _).le) (massSum_pos b A B).le)
      (div_nonneg hb' (by positivity)))
  · refine (add_le_add_right (min_le_left _ _) _).trans ?_
    linarith only [hs, hn]
  · exact add_le_add_right (min_le_right _ _) _
  · rcases min_choice (reserve b / massSum b A B) (B j / (200*(b:ℝ))) with h | h
    · rw [h]
      linarith only [hs, show 0 ≤ A j / (200*(b:ℝ)) from div_nonneg ha (by positivity)]
    · rw [h]
      linarith only [hs, hr]

end UAM.Bounded
