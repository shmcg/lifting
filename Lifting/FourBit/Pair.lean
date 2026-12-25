module

public import Lifting.FourBit.Cost
public import Lifting.FourBit.Norm

/-!
# Combining the two signed selectors

A rational lower bound for the power function supplies enough curvature
on the whole interval [0,4]. This avoids numerical estimates on real
powers. Hölder on the two addresses then pays for both local splits.
-/

@[expose] public section
noncomputable section
namespace FourBit.Positive
open Finset

private def q : ℝ := 199 / 99

/-- Bernoulli bounds the missing power by an affine function. Dividing
the square by this line gives a quadratic remainder of
`98.01 * (x-1)^2 / (99+x)`, sufficient even at the endpoint 4. -/
private theorem tangent {x : ℝ} (hx : 0 ≤ x) (h4 : x ≤ 4) :
    1 + p * (x - 1) + 0.95 * (x - 1)^2 ≤ x ^ p := by
  have ht := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith)
    (p := 1 / 100) (by norm_num) (by norm_num)
  rw [show 1 + (x - 1) = x by ring] at ht
  have h := mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hx p)
  rw [← Real.rpow_add_of_nonneg hx (by norm_num [p]) (by norm_num),
    show p + 1 / 100 = ((2 : ℕ) : ℝ) by norm_num [p], Real.rpow_natCast] at h
  apply le_of_mul_le_mul_right _ (show 0 < 1 + 1 / 100 * (x - 1) by linarith)
  refine le_trans ?_ h
  unfold p
  linarith only [mul_nonneg (show 0 ≤ 98.01 - 0.95 * (99 + x) by linarith)
    (sq_nonneg (x - 1))]

private theorem chord {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    Real.sqrt (1 + 1.8 * x) ^ q ≤ 1 + 1.9 * x := by
  have ht := rpow_one_add_le_one_add_mul_self (s := 1.8 * x) (by linarith)
    (p := 1 / 198) (by norm_num) (by norm_num)
  have hp : 0 < 1 + 1.8 * x := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le,
    show 1 / 2 * q = 1 + 1 / 198 by norm_num [q], Real.rpow_add hp, Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left ht hp.le).trans ?_
  nlinarith

private theorem sqrt_pow {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (1 + 0.95 * x) ^ p ≤ 1 + 0.95 * x := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith)
    (show 1 / 2 * p ≤ 1 by norm_num [p])).trans_eq (Real.rpow_one _)

private theorem two_holder {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a * c + b * d) / 2 ≤ ((a ^ q + b ^ q) / 2) ^ (1 / q) *
      ((c ^ p + d ^ p) / 2) ^ (1 / p) := by
  have hpq : Real.HolderConjugate q p := Real.holderConjugate_iff.mpr
    ⟨by norm_num [q], by norm_num [p, q]⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (univ : Finset Bool)
    (f := fun i => if i then a else b) (g := fun i => if i then c else d)
    hpq (by intro i _; split <;> assumption) (by intro i _; split <;> assumption)
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte] at h
  rw [Real.div_rpow (by positivity) (by norm_num),
      Real.div_rpow (by positivity) (by norm_num), div_mul_div_comm,
      ← Real.rpow_add (by norm_num), show 1 / q + 1 / p = 1 by norm_num [p, q],
      Real.rpow_one]
  exact div_le_div_of_nonneg_right h (by norm_num)

private theorem four_unit (u : Fin 4 → ℝ) (hu : ∀ i, 0 ≤ u i) (hm : mean u = 1) :
    1 + 0.95 * ((left u)^2 + (right u)^2) ≤ mean (fun i => u i ^ p) := by
  have h4 (i : Fin 4) : u i ≤ 4 := by
    unfold mean at hm
    fin_cases i <;> simp <;> linarith [hu 0, hu 1, hu 2, hu 3]
  have h := address_energy u
  rw [hm, Fin.sum_univ_four] at h
  have t (i : Fin 4) := tangent (hu i) (h4 i)
  unfold mean at hm ⊢
  linarith only [h, t 0, t 1, t 2, t 3, congrArg (p * ·) hm]

private theorem four_scaled (u : Fin 4 → ℝ) (hu : ∀ i, 0 ≤ u i) :
    |mean u| ^ p * (1 + 0.95 * ((left u / mean u)^2 + (right u / mean u)^2)) ≤
      mean (fun i => |u i| ^ p) := by
  have hc : 0 ≤ mean u := (abs_nonneg _).trans (nonneg_ratios hu).1
  rcases hc.eq_or_lt with h0|hpos
  · rw [← h0, abs_zero, Real.zero_rpow (by norm_num [p]), zero_mul]
    unfold mean
    positivity
  let w := fun i => u i / mean u
  have hw (i) : 0 ≤ w i := div_nonneg (hu i) hpos.le
  have hm : mean w = 1 := by
    unfold mean w
    field_simp
    unfold mean
    ring
  have hl : left w = left u / mean u := by unfold w left; ring
  have hr : right w = right u / mean u := by unfold w right; ring
  rw [← hl, ← hr, abs_of_pos hpos]
  refine (mul_le_mul_of_nonneg_left (four_unit w hw hm) (Real.rpow_nonneg hpos.le _)).trans ?_
  have e (i : Fin 4) : mean u ^ p * w i ^ p = |u i| ^ p := by
    rw [← Real.mul_rpow hpos.le (hw i), abs_of_nonneg (hu i)]
    unfold w
    rw [mul_div_cancel₀ _ hpos.ne']
  conv_lhs => rhs; unfold mean
  rw [← mul_div_assoc, mul_add, mul_add, mul_add, e, e, e, e]
  exact le_rfl

private theorem two_scaled {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |half a b| ^ p * (1 + 0.95 * (diff a b / half a b)^2) ≤
      (|a| ^ p + |b| ^ p) / 2 := by
  have hm : 0 ≤ half a b := by unfold half; positivity
  rcases hm.eq_or_lt with h0|hpos
  · rw [← h0, abs_zero, Real.zero_rpow (by norm_num [p]), zero_mul]
    positivity
  have hA := div_nonneg ha hpos.le
  have hB := div_nonneg hb hpos.le
  have h₁ := tangent hA ((div_le_iff₀ hpos).mpr (by unfold half; linarith))
  have h₂ := tangent hB ((div_le_iff₀ hpos).mpr (by unfold half; linarith))
  have ea : a / half a b - 1 = diff a b / half a b := by
    field_simp
    unfold half diff
    ring
  have eb : b / half a b - 1 = -(diff a b / half a b) := by
    field_simp
    unfold half diff
    ring
  rw [ea] at h₁
  rw [eb] at h₂
  have h : 1 + 0.95 * (diff a b / half a b)^2 ≤
      ((a / half a b) ^ p + (b / half a b) ^ p) / 2 := by linarith
  rw [abs_of_pos hpos, abs_of_nonneg ha, abs_of_nonneg hb]
  refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hpos.le _)).trans ?_
  rw [← mul_div_assoc, mul_add, ← Real.mul_rpow hpos.le hA, ← Real.mul_rpow hpos.le hB,
    mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']

variable {α : Type} [Fintype α] {μ : α → ℝ}

private def costA (μ c h : α → ℝ) : ℝ :=
  Real.sqrt (1 + 1.8 * en (tilt μ c) (ratio h c))

private def costB (μ m d : α → ℝ) : ℝ :=
  lp μ m * Real.sqrt (1 + 0.95 * en (tilt μ m) (ratio d m))

private theorem ratio_bound (hμ : Law μ) {c h : α → ℝ} (hch : ∀ i, |h i| ≤ c i) :
    en μ (ratio h c) ≤ 1 := by
  refine le_trans ?_ hμ.mass.le
  refine sum_le_sum fun i _ => mul_le_of_le_one_right (hμ.nn i) ?_
  change (h i / c i) ^ 2 ≤ 1
  rcases ((abs_nonneg _).trans (hch i)).eq_or_lt with h0|hpos
  · simp [← h0]
  rw [← sq_abs, abs_div, abs_of_pos hpos]
  exact pow_le_one₀ (by positivity) ((div_le_iff₀ hpos).mpr (by simpa using hch i))

private theorem costA_bound (hμ : Law μ) {c h : α → ℝ} (hch : ∀ i, |h i| ≤ c i) :
    costA μ c h ^ q ≤ 1 + 1.9 * en (tilt μ c) (ratio h c) :=
  chord (en_nonneg (tilt_law hμ c) _) (ratio_bound (tilt_law hμ c) hch)

private theorem weighted_pair (hμ : Law μ) (c f g : α → ℝ) :
    mom μ c * (1 + 0.95 * (en (tilt μ c) f + en (tilt μ c) g)) =
      avg μ (fun i => |c i| ^ p * (1 + 0.95 * (f i ^ 2 + g i ^ 2))) := by
  rw [← mom_tilt hμ c (fun i => 1 + 0.95 * (f i ^ 2 + g i ^ 2))]
  congr 1
  unfold en avg
  simp only [mul_add, mul_one, sum_add_distrib, (tilt_law hμ c).mass,
    mul_left_comm _ (0.95 : ℝ), mul_sum]

private theorem alice_bound (hμ : Law μ) (u : α → Fin 4 → ℝ) (hu : ∀ x i, 0 ≤ u x i) :
    lp μ (mean ∘ u) * ((costA μ (mean ∘ u) (left ∘ u) ^ q +
      costA μ (mean ∘ u) (right ∘ u) ^ q) / 2) ^ (1 / q) ≤ whole μ u := by
  let c := mean ∘ u
  let a := left ∘ u
  let b := right ∘ u
  let X := en (tilt μ c) (ratio a c)
  let Y := en (tilt μ c) (ratio b c)
  have hX : 0 ≤ X := en_nonneg (tilt_law hμ c) _
  have hY : 0 ≤ Y := en_nonneg (tilt_law hμ c) _
  have hl : costA μ c a ^ q ≤ 1 + 1.9 * X :=
    costA_bound hμ (fun i => (nonneg_ratios (hu i)).1)
  have hr : costA μ c b ^ q ≤ 1 + 1.9 * Y :=
    costA_bound hμ (fun i => (nonneg_ratios (hu i)).2)
  have h0 : 0 ≤ (costA μ c a ^ q + costA μ c b ^ q) / 2 := by
    unfold costA
    positivity
  have h1 : 1 ≤ 1 + 0.95 * (X + Y) := by linarith
  calc
    _ ≤ lp μ c * (1 + 0.95 * (X + Y)) ^ (1 / p) :=
      mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow h0 (show _ ≤ 1 + 0.95 * (X + Y) by linarith only [hl, hr])
          (by norm_num [q] : 0 ≤ 1 / q)).trans
          (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [p, q]))) (lp_nonneg hμ c)
    _ ≤ _ := by
      rw [lp, ← Real.mul_rpow (mom_nonneg hμ c) (zero_le_one.trans h1)]
      apply Real.rpow_le_rpow (mul_nonneg (mom_nonneg hμ c) (zero_le_one.trans h1)) _
        (by norm_num [p])
      rw [weighted_pair hμ c (ratio a c) (ratio b c)]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (four_scaled (u i) (hu i)) (hμ.nn i)

private theorem costB_bound (hμ : Law μ) (a b : α → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) :
    costB μ (fun i => half (a i) (b i)) (fun i => diff (a i) (b i)) ^ p ≤
      avg μ (fun i => (|a i| ^ p + |b i| ^ p) / 2) := by
  let m := fun i => half (a i) (b i)
  let d := fun i => diff (a i) (b i)
  have he : en (tilt μ m) (fun _ => 0) = 0 := by simp [en, avg]
  rw [costB, Real.mul_rpow (lp_nonneg hμ m) (Real.sqrt_nonneg _), lp_pow hμ m]
  refine (mul_le_mul_of_nonneg_left
    (sqrt_pow (en_nonneg (tilt_law hμ m) (ratio d m))) (mom_nonneg hμ m)).trans ?_
  have hh := weighted_pair hμ m (ratio d m) (fun _ => 0)
  simp only [he, zero_pow (by decide : 2 ≠ 0), add_zero] at hh
  rw [hh]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (two_scaled (ha i) (hb i)) (hμ.nn i)

private theorem costB_nonneg (hμ : Law μ) (m d : α → ℝ) : 0 ≤ costB μ m d :=
  mul_nonneg (lp_nonneg hμ m) (Real.sqrt_nonneg _)

private theorem bob_bound (hμ : Law μ) (v : α → Fin 4 → ℝ) (hv : ∀ x i, 0 ≤ v x i) :
    ((costB μ (fun x => half (v x 0) (v x 3)) (fun x => diff (v x 0) (v x 3)) ^ p +
      costB μ (fun x => half (v x 1) (v x 2)) (fun x => diff (v x 1) (v x 2)) ^ p) / 2) ^
      (1 / p) ≤ whole μ v := by
  apply Real.rpow_le_rpow (div_nonneg
    (add_nonneg (Real.rpow_nonneg (costB_nonneg hμ _ _) _)
      (Real.rpow_nonneg (costB_nonneg hμ _ _) _)) (by norm_num)) _ (by norm_num [p])
  refine (div_le_div_of_nonneg_right
    (add_le_add (costB_bound hμ _ _ (fun i => hv i 0) (fun i => hv i 3))
      (costB_bound hμ _ _ (fun i => hv i 1) (fun i => hv i 2))) (by norm_num)).trans ?_
  unfold avg
  rw [← sum_add_distrib, sum_div]
  refine sum_le_sum fun i _ => le_of_eq ?_
  unfold mean
  ring

/-- The average cost of the two address splits is bounded by the product
of the input norms, for any probability distribution on suffixes. -/
theorem pair_bound (hμ : Law μ) (u v : α → Fin 4 → ℝ)
    (hu : ∀ x i, 0 ≤ u x i) (hv : ∀ x i, 0 ≤ v x i) :
    (pairCost μ (mean ∘ u) (left ∘ u) (fun x => half (v x 0) (v x 3))
      (fun x => diff (v x 0) (v x 3)) +
    pairCost μ (mean ∘ u) (right ∘ u) (fun x => half (v x 1) (v x 2))
      (fun x => diff (v x 1) (v x 2))) / 2 ≤ whole μ u * whole μ v := by
  let c := mean ∘ u
  let a := costA μ c (left ∘ u)
  let b := costA μ c (right ∘ u)
  let d := costB μ (fun x => half (v x 0) (v x 3)) (fun x => diff (v x 0) (v x 3))
  let e := costB μ (fun x => half (v x 1) (v x 2)) (fun x => diff (v x 1) (v x 2))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hd : 0 ≤ d := costB_nonneg hμ _ _
  have he : 0 ≤ e := costB_nonneg hμ _ _
  have hc := lp_nonneg hμ c
  have hU : 0 ≤ whole μ u := by
    apply Real.rpow_nonneg
    apply sum_nonneg
    intro i _
    apply mul_nonneg (hμ.nn i)
    unfold mean
    positivity
  calc
    _ = lp μ c * ((a * d + b * e) / 2) := by
      dsimp only [a, b, c, d, e, costA, costB, pairCost]
      ring
    _ ≤ lp μ c * (((a ^ q + b ^ q) / 2) ^ (1 / q) *
        ((d ^ p + e ^ p) / 2) ^ (1 / p)) :=
      mul_le_mul_of_nonneg_left (two_holder ha hb hd he) hc
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul (alice_bound hμ u hu) (bob_bound hμ v hv) (by positivity) hU

end FourBit.Positive
