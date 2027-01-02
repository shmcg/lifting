module

public import Lifting.Balanced.PositiveTerms

@[expose] public section

/-! Average the six terms over scales, counting only terms active on the output. -/
noncomputable section
namespace Balanced.Positive
open Finset Config
open scoped BigOperators
set_option linter.concreteInstances false
variable [cfg : Config]
abbrev Slot := Fin countScales × Term
def tag (i : Slot) : Option Bool := i.2.1
def coeff (T : ℝ) (i : Slot) : ℝ := weight (cut T i.1) i.2 / countScales
def part {α : Type} (bob : Bool) (T : ℝ) (f : α → ℝ) (i : Slot) (x : α) : ℝ :=
  factor bob (cut T i.1) i.2 (f x)

theorem coeff_nn {T : ℝ} (hT : 0 ≤ T) (i : Slot) : 0 ≤ coeff T i :=
  div_nonneg (weight_nn (cut_bounds hT i.1).1 (cut_bounds hT i.1).2 _) (by positivity)

theorem part_nn {α : Type} (bob : Bool) {T : ℝ} (hT : 0 ≤ T) (f : α → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (i : Slot) (x : α) :
    0 ≤ part bob T f i x :=
  factor_nn (cut_bounds hT i.1).1 (cut_bounds hT i.1).2 bob _ (hf x)

variable {α β : Type} [Fintype α] [Fintype β] {μ : α → ℝ} {ν : β → ℝ}

omit [Fintype α] [Fintype β] in
theorem parts_eq {T : ℝ} (hT : 0 ≤ T) (f : α → ℝ) (g : β → ℝ) (b : Bool) (x : α) (y : β) :
    (∑ i, (coeff T i * lit (tag i) b) * (part false T f i x * part true T g i y)) =
      1 + sgn b * f x * g y := by
  rw [Fintype.sum_prod_type]
  simp only [coeff, tag, part, div_mul_eq_mul_div, ← sum_div]
  have h j := terms_eq (cut_bounds hT j).1 (cut_bounds hT j).2 b (f x) (g y)
  simp_rw [h]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast countScales_pos.ne'

def price (T : ℝ) (b : Bool) (i : Slot) : ℝ :=
  gain ^ width1 (tag i) * (coeff T i * lit (tag i) b)

theorem price_nn {T : ℝ} (hT : 0 ≤ T) (b : Bool) (i : Slot) : 0 ≤ price T b i :=
  mul_nonneg (pow_nonneg (le_trans zero_le_one gain_gt.le) _)
    (mul_nonneg (coeff_nn hT i) (lit_nn _ _))

theorem parts_bound (hμ : Law μ) (f : α → ℝ) {T : ℝ} (hT : 0 ≤ T) (bob b : Bool) :
    (∑ i, price T b i * lp μ (part bob T f i) ^ 2) ≤
      (∑ j : Fin countScales, sideEnergy μ f (cut T j)) / countScales := by
  rw [Fintype.sum_prod_type, sum_div]
  apply sum_le_sum
  intro j _
  have h := terms_bound hμ f (cut_bounds hT j).1 (cut_bounds hT j).2 bob b
  refine le_trans ?_ (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (countScales : ℝ)))
  rw [sum_div]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  unfold part
  simp only [price, coeff, tag, charge]
  ring

omit cfg in
theorem weighted_cs {ι : Type} [Fintype ι] (w a b : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * (a i * b i)) ≤
      Real.sqrt (∑ i, w i * a i ^ 2) * Real.sqrt (∑ i, w i * b i ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => Real.sqrt (w i) * a i)
    (fun i => Real.sqrt (w i) * b i)
  simp only [mul_pow, Real.sq_sqrt (hw _)] at h
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw _)]

theorem product_bound (hμ : Law μ) (hν : Law ν) (f : α → ℝ) (g : β → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (b : Bool) {A B : ℝ}
    (ha : (∑ j, sideEnergy μ f (cut T j)) / countScales ≤ A)
    (hb : (∑ j, sideEnergy ν g (cut T j)) / countScales ≤ B) :
    (∑ i, price T b i * (lp μ (part false T f i) * lp ν (part true T g i))) ≤
      Real.sqrt A * Real.sqrt B := by
  apply le_trans (weighted_cs _ (fun i => lp μ (part false T f i))
    (fun i => lp ν (part true T g i)) (price_nn hT b))
  exact mul_le_mul (Real.sqrt_le_sqrt ((parts_bound hμ f hT false b).trans ha))
    (Real.sqrt_le_sqrt ((parts_bound hν g hT true b).trans hb))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end Balanced.Positive

