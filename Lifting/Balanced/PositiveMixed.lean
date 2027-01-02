module

public import Lifting.Balanced.PositiveSplit

@[expose] public section

/-! Restoring the auxiliary variables by a tilted law. -/
noncomputable section
namespace Balanced.Positive
open Finset Config
open scoped BigOperators
set_option linter.concreteInstances false
variable [cfg : Config]

/-- The additional cost of restoring the exponent is proportional to its gap from two. -/
def a : ℝ := biasCost + (5/2)*(2-p)
theorem a_gt : 1 < a := by unfold a biasCost; nlinarith [e0,p2]
theorem a_one : 1 ≤ a := a_gt.le
theorem a_pos : 0 < a := one_pos.trans_le a_one

private theorem biasCost_le : biasCost ≤ 1 + (32/5)*e := by
  unfold biasCost
  linarith [mul_le_mul_of_nonneg_left e1 e0.le]

theorem config_slack {κ : ℝ} (hκ : 0 ≤ κ) (hlt : κ < 1) (he : e = (1-κ)/32)
    (hp : 2-p ≤ e) : e ≤ 1 - a*κ := by
  have hb : a ≤ 1+9*e := by unfold a; linarith [biasCost_le, e0]
  linarith [mul_le_mul_of_nonneg_right hb hκ, mul_le_of_le_one_right e0.le hlt.le, e0]

omit cfg in
theorem avg_unif {α : Type} [Fintype α] (f : α → ℝ) :
    avg (unif α) f = 𝔼 x, f x := by
  rw [Fintype.expect_eq_sum_div_card, avg]
  unfold unif
  rw [← mul_sum, div_eq_mul_inv, mul_comm]

private theorem chord (hp : 2-p ≤ e) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    1 + biasCost*x ≤ Real.sqrt (1+a*x) ^ p := by
  have hc : 0 ≤ biasCost := by have := e0; unfold biasCost; positivity
  have ha := a_pos
  have h := rpow_one_add_le_one_add_mul_self (s := a*x) (by nlinarith)
    (p := 1 - p/2) (by linarith [p2]) (by linarith [p1])
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ (1+a*x)^(p/2) by positivity)
  rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one] at hm
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), one_div_mul_eq_div]
  apply le_of_mul_le_mul_right _ (show 0 < 1+(1-p/2)*(a*x) by
    have : 0 ≤ 1-p/2 := by linarith [p2]
    positivity)
  refine le_trans ?_ hm
  have hlt : 1+biasCost*x ≤ 2.64 := by
    linarith [mul_le_of_le_one_right hc hx', biasCost_le, e1]
  have hε : 0 ≤ 1-p/2 := by linarith [p2]
  have h1 : (1-p/2) * a ≤ (1.89/2)*(2-p) := by
    have ht : a ≤ 1.89 := by unfold a; linarith [biasCost_le, e1]
    linarith [mul_le_mul_of_nonneg_left ht hε]
  have h2 := mul_le_mul hlt h1 (mul_nonneg hε ha.le) (by norm_num)
  unfold a at *
  linarith only [mul_le_mul_of_nonneg_right h2 hx, mul_nonneg (sub_nonneg.mpr p2.le) hx]

variable {α Ω : Type} [Fintype α] [Fintype Ω] {μ : α → ℝ}

def penCost (μ c d : α → ℝ) : ℝ :=
  lp μ c * Real.sqrt (1 + biasCost * en (tilt μ c) (ratio d c))

theorem penCost_nn (hμ : Law μ) (c d : α → ℝ) : 0 ≤ penCost μ c d :=
  mul_nonneg (lp_nonneg hμ c) (Real.sqrt_nonneg _)

def env (c d : α → ℝ) (x : α) : ℝ := Real.sqrt ((c x)^2 + a*(d x)^2)

theorem penCost_le (hp : 2-p ≤ e) (hμ : Law μ) (c d : α → ℝ)
    (hd : ∀ x, |d x| ≤ c x) :
    penCost μ c d ≤ lp μ (env c d) := by
  have hc : 0 ≤ biasCost := by have := e0; unfold biasCost; positivity
  have hpos := a_pos
  have ht := tilt_law hμ c
  have hE := en_nonneg ht (ratio d c)
  have h1 : 1 ≤ 1 + biasCost * en (tilt μ c) (ratio d c) := by
    apply le_add_of_nonneg_right
    positivity
  apply le_of_not_gt
  intro hgt
  have hstrict := Real.rpow_lt_rpow (lp_nonneg hμ (env c d)) hgt p_pos
  rw [lp_pow hμ _, penCost, Real.mul_rpow (lp_nonneg hμ c) (Real.sqrt_nonneg _),
    lp_pow hμ c, Real.sqrt_eq_rpow, ← Real.rpow_mul (zero_le_one.trans h1)] at hstrict
  apply hstrict.not_ge
  refine le_trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le h1 (show 1 / 2 * p ≤ 1 by
      linarith [p2])).trans_eq (Real.rpow_one _)) (mom_nonneg hμ c)) ?_
  have hsum :
      (1 + biasCost * en (tilt μ c) (ratio d c)) =
        avg (tilt μ c) (fun i => 1 + biasCost * ratio d c i ^ 2) := by
    unfold en avg
    simp only [mul_add, mul_one, sum_add_distrib, ht.mass,
      mul_left_comm _ biasCost, mul_sum]
  rw [hsum, mom_tilt hμ c]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hμ.nn i)
  dsimp only
  have hi := (abs_nonneg _).trans (hd i)
  rcases hi.eq_or_lt with h0 | h0
  · rw [← h0, abs_zero, Real.zero_rpow p_ne, zero_mul]
    positivity
  have hrat : ratio d c i ^ 2 ≤ 1 := by
    rw [ratio, ← sq_abs, abs_div, abs_of_pos h0]
    exact pow_le_one₀ (by positivity) ((div_le_iff₀ h0).mpr (by simpa using hd i))
  refine (mul_le_mul_of_nonneg_left (chord hp (sq_nonneg _) hrat)
    (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq ?_
  rw [← Real.mul_rpow (abs_nonneg _) (Real.sqrt_nonneg _), env, abs_of_nonneg (Real.sqrt_nonneg _),
      ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  congr 2
  unfold ratio
  field_simp

/-- Mixed norm inequality, with a pointwise majorant that may vanish. -/
theorem mixed (hμ : Law μ) (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : Ω → α → ℝ) (h : α → ℝ)
    (hf : ∀ x, (∑ i, w i * (f i x)^2) ≤ h x ^ 2) :
    (∑ i, w i * lp μ (f i)^2) ≤ lp μ h ^ 2 := by
  let t := tilt μ h
  let g (i : Ω) (x : α) := f i x / h x
  have ht : Law t := tilt_law hμ h
  have hg (x) : (∑ i, w i * g i x ^ 2) ≤ 1 := by
    unfold g
    simp only [div_pow, ← mul_div_assoc, ← sum_div]
    by_cases hx : h x = 0
    · simp [hx]
    exact (div_le_iff₀ (sq_pos_of_ne_zero hx)).mpr (by simpa using hf x)
  have hb : (∑ i, w i * en t (g i)) ≤ 1 := by
    unfold en avg
    simp only [mul_sum]
    rw [sum_comm]
    refine le_trans ?_ ht.mass.le
    refine sum_le_sum fun x _ => ?_
    simp_rw [mul_left_comm (w _) (t x), ← mul_sum]
    exact mul_le_of_le_one_right (ht.nn x) (hg x)
  calc
    _ ≤ ∑ i, lp μ h ^ 2 * (w i * en t (g i)) := by
      apply sum_le_sum
      intro i _
      rcases (hw i).eq_or_lt with hz|hi
      · simp [← hz]
      have hid : (fun x => h x * g i x) = f i := by
        funext x
        unfold g
        by_cases hx : h x = 0
        · have h0 := (single_le_sum (s := univ) (f := fun j => w j * (f j x)^2)
            (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (mem_univ i)).trans (hf x)
          rw [hx, zero_pow (by decide : 2 ≠ 0)] at h0
          have hz : f i x = 0 := by
            by_contra hne
            exact (mul_pos hi (sq_pos_of_ne_zero hne)).not_ge h0
          simp [hz]
        · exact mul_div_cancel₀ _ hx
      have hnorm := lp_restore hμ h (g i)
      rw [hid] at hnorm
      rw [hnorm, mul_pow, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (lp_sq_le ht _) hi.le)
        (sq_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (sq_nonneg _) hb

end Balanced.Positive

