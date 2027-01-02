module

public import Lifting.Balanced.PositiveMixed

@[expose] public section

/-! A quantitative change of norm on a finite alphabet. -/
noncomputable section
namespace Balanced.Positive
open Finset Config
open scoped BigOperators
set_option linter.concreteInstances false
variable [cfg : Config]

private theorem tangent {b x n : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hn : (2-p)*(n+2) ≤ 1-b) (hx : 0 ≤ x) (hx' : x ≤ n) :
    1 + p * (x - 1) + b * (x-1)^2 ≤ x^p := by
  have h1 := p1
  have h2 := p2
  have ht := rpow_one_add_le_one_add_mul_self (s := x-1) (by linarith)
    (p := 2-p) (by linarith) (by linarith)
  rw [show 1+(x-1) = x by ring] at ht
  have h := mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hx p)
  rw [← Real.rpow_add_of_nonneg hx (by linarith) (by linarith),
    show p + (2-p) = 2 by ring, Real.rpow_two] at h
  have hpos : 0 < 1+(2-p)*(x-1) := by nlinarith
  apply le_of_mul_le_mul_right _ hpos
  refine le_trans ?_ h
  have ht' : 0 ≤ b * (2-p) := by nlinarith
  have hcap : b * (1+(2-p)*(x-1)) ≤ (1-(2-p))^2 := by
    have hbx : b*((2-p)*x) ≤ (2-p)*n := by
      refine le_trans (mul_le_of_le_one_left (by nlinarith) hb') ?_
      exact mul_le_mul_of_nonneg_left hx' (by linarith)
    linarith only [ht', hbx, hn, sq_nonneg (2-p)]
  linarith only [mul_le_mul_of_nonneg_right hcap (sq_nonneg (x-1))]

variable {X Ω α : Type} [Fintype X] [Nonempty X] [Fintype Ω] [Fintype α]

private theorem unit_bound {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hn : (2-p)*((Fintype.card X:ℝ)+2) ≤ 1-b)
    (u : X → ℝ) (hu : ∀ x, 0 ≤ u x) (hm : (𝔼 x, u x) = 1) :
    1 + b*((𝔼 x, (u x)^2)-1) ≤ (normp p u)^2 := by
  have hsum : (∑ x, u x) = (Fintype.card X:ℝ) := by
    rw [← Fintype.card_mul_expect, hm, mul_one]
  have hlt (x : X) : u x ≤ (Fintype.card X:ℝ) := by
    rw [← hsum]
    exact single_le_sum (fun i _ => hu i) (mem_univ x)
  have hbound (x : X) :
      1 + p * (u x - 1) + b*((u x)^2 - 2*u x + 1) ≤ |u x|^p := by
    rw [abs_of_nonneg (hu _)]
    convert tangent hb hb' hn (hu x) (hlt x) using 1
    ring
  have h := expect_le_expect (s := univ) (fun i _ => hbound i)
  have hvar : 1 ≤ 𝔼 x, (u x)^2 := by
    have hh := expect_le_expect (s := univ) (fun i _ =>
      show 2*u i - 1 ≤ (u i)^2 by nlinarith [sq_nonneg (u i - 1)])
    rw [expect_sub_distrib, ← mul_expect, hm, Fintype.expect_const] at hh
    linarith
  simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, hm, Fintype.expect_const] at h
  have h1 : 1 ≤ 𝔼 x, |u x|^p := by nlinarith
  unfold normp
  rw [← Real.rpow_mul_natCast (zero_le_one.trans h1)]
  refine le_trans (show 1+b*((𝔼 x, (u x)^2)-1) ≤ 𝔼 x, |u x|^p by linarith) ?_
  refine le_trans (Real.rpow_one _).symm.le (Real.rpow_le_rpow_of_exponent_le h1 ?_)
  norm_num
  rw [← div_eq_inv_mul, le_div_iff₀ p_pos]
  linarith [p2]

theorem finite_bound {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hn : (2-p)*((Fintype.card X:ℝ)+2) ≤ 1-b)
    (u : X → ℝ) (hu : ∀ x, 0 ≤ u x) :
    (𝔼 x, u x)^2 + b*((𝔼 x, (u x)^2)-(𝔼 x, u x)^2) ≤ (normp p u)^2 := by
  let m := 𝔼 x, u x
  have hm : 0 ≤ m := expect_nonneg (fun i _ => hu i)
  rcases hm.eq_or_lt with h0 | hpos
  · have hzero : u = 0 := (Fintype.expect_eq_zero_iff_of_nonneg hu).mp h0.symm
    rw [hzero]
    simp only [Pi.zero_apply, expect_const_zero, zero_pow (by decide : 2 ≠ 0),
      sub_zero, mul_zero, add_zero]
    positivity
  let v := fun x => u x / m
  have hv (x) : 0 ≤ v x := div_nonneg (hu x) hpos.le
  have hm' : (𝔼 x, v x) = 1 := by
    unfold v
    rw [← expect_div]
    exact div_self hpos.ne'
  have he : m * normp p v = normp p u := by
    unfold normp
    have hpow : m ^ p * (𝔼 x, |v x| ^ p) = (𝔼 x, |u x| ^ p) := by
      rw [mul_expect]
      apply expect_congr rfl
      intro x _
      rw [abs_of_nonneg (hv x), abs_of_nonneg (hu x), ← Real.mul_rpow hpos.le (hv x)]
      simp [v, mul_div_cancel₀ _ hpos.ne']
    rw [← hpow, Real.mul_rpow (Real.rpow_nonneg hpos.le _) (expect_nonneg
      (fun x _ => Real.rpow_nonneg (abs_nonneg _) _)), one_div,
      Real.rpow_rpow_inv hpos.le p_ne]
  have hscale : m^2 * (𝔼 x, (v x)^2) = 𝔼 x, (u x)^2 := by
    rw [mul_expect]
    apply expect_congr rfl
    intro x _
    rw [← mul_pow]
    simp [v, mul_div_cancel₀ _ hpos.ne']
  rw [← he, mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (unit_bound hb hb' hn v hv hm') (sq_nonneg m))
  change m^2 + b*((𝔼 x, (u x)^2)-m^2) ≤ _
  rw [← hscale]
  exact le_of_eq (by ring)

end Balanced.Positive

