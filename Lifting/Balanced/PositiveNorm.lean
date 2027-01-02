module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Auxiliary estimates for positive recovery on arbitrary finite alphabets

The geometric scale argument is adapted from the four-bit proof. The exponent,
number of scales and activation charge now vary with the variance gap.
-/

noncomputable section
namespace Balanced.Positive
open Finset

class Config where
  p : ℝ
  e : ℝ
  countScales : ℕ
  p1 : 1 < p
  p2 : p < 2
  e0 : 0 < e
  e1 : e ≤ 1/10
  he : 32 ≤ countScales * e

open Config
set_option linter.concreteInstances false
variable [cfg : Config]
theorem p_pos : 0 < p := lt_trans zero_lt_one p1
theorem p_ne : p ≠ 0 := p_pos.ne'
theorem countScales_pos : 0 < countScales := by
  by_contra! h
  have h' := he
  rw [Nat.eq_zero_of_le_zero h] at h'
  norm_num at h'

variable {α : Type} [Fintype α]
structure Law (μ : α → ℝ) : Prop where
  nn : ∀ i, 0 ≤ μ i
  mass : ∑ i, μ i = 1

def avg (μ f : α → ℝ) : ℝ := ∑ i, μ i * f i
def en (μ f : α → ℝ) : ℝ := avg μ fun i => f i ^ 2
def mom (μ f : α → ℝ) : ℝ := avg μ fun i => |f i| ^ p
def lp (μ f : α → ℝ) : ℝ := mom μ f ^ (1 / p)
/-- Change measure by the p-th power of a factor. If its moment vanishes,
restoration costs zero and the original law can be retained. -/
def tilt (μ c : α → ℝ) : α → ℝ :=
  if mom μ c = 0 then μ else fun i => μ i * |c i| ^ p / mom μ c
def ratio (h c : α → ℝ) : α → ℝ := fun i => h i / c i
def unif (α : Type) [Fintype α] : α → ℝ := fun _ => (Fintype.card α : ℝ)⁻¹

omit cfg in
theorem unif_law (α : Type) [Fintype α] [Nonempty α] : Law (unif α) where
  nn _ := by unfold unif; positivity
  mass := by simp [unif, Fintype.card_ne_zero]
variable {μ : α → ℝ}
omit cfg in
theorem en_nonneg (hμ : Law μ) (f : α → ℝ) : 0 ≤ en μ f :=
  sum_nonneg fun i _ => mul_nonneg (hμ.nn i) (sq_nonneg (f i))

theorem mom_nonneg (hμ : Law μ) (f : α → ℝ) : 0 ≤ mom μ f :=
  sum_nonneg fun i _ => mul_nonneg (hμ.nn i) (Real.rpow_nonneg (abs_nonneg _) _)

theorem lp_nonneg (hμ : Law μ) (f : α → ℝ) : 0 ≤ lp μ f :=
  Real.rpow_nonneg (mom_nonneg hμ f) _

theorem lp_pow (hμ : Law μ) (f : α → ℝ) : lp μ f ^ p = mom μ f := by
  rw [lp, one_div, Real.rpow_inv_rpow (mom_nonneg hμ f) (by linarith [p1, p2])]

theorem lp_sq_le (hμ : Law μ) (f : α → ℝ) : lp μ f ^ 2 ≤ en μ f := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow univ μ (fun i => |f i| ^ p)
    (fun i _ => hμ.nn i) hμ.mass (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
    (show 1 ≤ 2 / p by rw [le_div_iff₀ p_pos]; linarith [p2])
  rw [lp, ← Real.rpow_mul_natCast (mom_nonneg hμ f),
    show 1 / p * ((2 : ℕ) : ℝ) = 2 / p by ring]
  refine h.trans (sum_le_sum fun i _ => ?_)
  rw [← Real.rpow_mul (abs_nonneg _), show p * (2 / p) = 2 by field_simp [p_ne],
    Real.rpow_two, sq_abs]

theorem tilt_law (hμ : Law μ) (c : α → ℝ) : Law (tilt μ c) := by
  unfold tilt
  split
  · exact hμ
  · rename_i h
    refine ⟨fun i => div_nonneg (mul_nonneg (hμ.nn i) (Real.rpow_nonneg (abs_nonneg _) _))
      (mom_nonneg hμ c), ?_⟩
    rw [← sum_div]
    exact div_self h

/-- A zero moment makes each summand vanish, so no support restriction is needed. -/
theorem mom_tilt (hμ : Law μ) (c f : α → ℝ) :
    mom μ c * avg (tilt μ c) f = avg μ (fun i => |c i| ^ p * f i) := by
  unfold avg
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_assoc (μ i)]
  unfold tilt
  split
  · rename_i h
    have hi0 : μ i * |c i| ^ p = 0 := (sum_eq_zero_iff_of_nonneg (s := univ)
      (f := fun j => μ j * |c j| ^ p)
      (fun j _ => mul_nonneg (hμ.nn j) (Real.rpow_nonneg (abs_nonneg _) _))).mp h i hi
    rw [h, hi0, zero_mul, zero_mul]
  · rename_i h
    rw [← mul_assoc, mul_div_cancel₀ _ h]

theorem lp_restore (hμ : Law μ) (c f : α → ℝ) :
    lp μ (fun i => c i * f i) = lp μ c * lp (tilt μ c) f := by
  have hm : mom μ (fun i => c i * f i) = mom μ c * mom (tilt μ c) f := by
    change avg μ (fun i => |c i * f i| ^ p) = mom μ c * avg (tilt μ c) (fun i => |f i| ^ p)
    rw [mom_tilt hμ c (fun i => |f i| ^ p)]
    simp only [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rw [lp, hm, Real.mul_rpow (mom_nonneg hμ c) (mom_nonneg (tilt_law hμ c) f)]
  rfl

/-- Elementary secant bound for raising a moment to power `2 / p`. -/
private theorem power_gap {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) :
    a ^ 2 - b ^ 2 ≤ 2 * a ^ (2 - p) * (a ^ p - b ^ p) := by
  have ha := hb.trans h
  have factor (x : ℝ) (hx : 0 ≤ x) : x ^ (p - 1) * x = x ^ p := by
    rw [← Real.rpow_add_one' hx (by linarith [p1]), sub_add_cancel]
  have hdiff : a ^ (p - 1) * (a - b) ≤ a ^ p - b ^ p := by
    rw [mul_sub, factor a ha, ← factor b hb]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hb h (by linarith [p1, p2])) hb) _
  have hexp : a ^ (2 - p) * a ^ (p - 1) = a := by
    rw [← Real.rpow_add_of_nonneg ha (by linarith [p1, p2]) (by linarith [p1, p2]),
      show (2 - p) + (p - 1) = 1 by ring, Real.rpow_one]
  calc
    _ ≤ 2 * a * (a - b) := by nlinarith [sq_nonneg (a - b)]
    _ = 2 * a ^ (2 - p) * (a ^ (p - 1) * (a - b)) := by
      rw [← mul_assoc, mul_assoc 2 _ (a ^ (p - 1)), hexp]
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiff
      (mul_nonneg (by norm_num) (Real.rpow_nonneg ha _))

private theorem tail_coeff {a l z v : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hz : 0 ≤ z)
    (hv : 0 ≤ v) (ha' : a ≤ 4 * l) (hz' : z ≤ 2 * v) :
    2 * a ^ (2 - p) * z ^ p ≤ 16 * l ^ (2 - p) * v ^ p := by
  have hk : (2 : ℝ) ^ (2 - p) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show 2 - p ≤ 1 by linarith [p1, p2])).trans_eq (Real.rpow_one _)
  have hpow : (2 : ℝ) ^ (2 - p) * 2 ^ p = 4 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel, Real.rpow_two]
    norm_num
  calc
    _ ≤ 2 * (4 * l) ^ (2 - p) * (2 * v) ^ p :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha ha' (by linarith [p1, p2]))
        (by norm_num)) (Real.rpow_le_rpow hz hz' (by linarith [p1, p2]))
        (Real.rpow_nonneg hz _) (by positivity)
    _ = (2 * 2 ^ (2 - p) * (2 ^ (2 - p) * 2 ^ p)) * l ^ (2 - p) * v ^ p := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) hl,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2),
        Real.mul_rpow (by norm_num) hv]
      ring
    _ ≤ _ := by
      rw [hpow]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hv _)
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hl _)

/-- Truncate at the floor and charge high inputs at the smaller power `p`. -/
theorem lp_tail (hμ : Law μ) {l : ℝ} (hl : 0 ≤ l) (v Z : α → ℝ)
    (hZ : ∀ i, 0 ≤ Z i) (hbig : ∀ i, l < v i → Z i ≤ 2 * v i)
    (h2 : en μ Z ≤ 16 * l ^ 2) :
    lp μ Z ^ 2 ≤ avg μ (fun i => if l < v i then 16 * l ^ (2 - p) * v i ^ p else Z i ^ 2) := by
  let W : α → ℝ := fun i => if l < v i then 0 else Z i
  have hle : lp μ W ≤ lp μ Z := by
    apply Real.rpow_le_rpow (mom_nonneg hμ W) _ (one_div_nonneg.mpr p_pos.le)
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith [p1, p2])) (hμ.nn i)
    dsimp [W]
    split
    · rw [abs_zero]
      exact abs_nonneg _
    · exact le_rfl
  have hcap : lp μ Z ≤ 4 * l := by
    nlinarith [(lp_sq_le hμ Z).trans h2]
  have hg := power_gap (lp_nonneg hμ W) hle
  rw [lp_pow hμ Z, lp_pow hμ W] at hg
  calc
    _ ≤ en μ W + 2 * lp μ Z ^ (2 - p) * (mom μ Z - mom μ W) := by
      linarith [lp_sq_le hμ W]
    _ ≤ _ := by
      unfold en mom avg
      rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      dsimp [W]
      split
      · rename_i hi
        have hi' := tail_coeff (lp_nonneg hμ Z) hl (hZ i) (hl.trans hi.le) hcap (hbig i hi)
        rw [abs_of_nonneg (hZ i), abs_zero, Real.zero_rpow (by linarith [p1, p2])]
        linarith only [mul_le_mul_of_nonneg_left hi' (hμ.nn i)]
      · simp


end Balanced.Positive

