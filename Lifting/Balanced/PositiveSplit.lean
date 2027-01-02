module

public import Lifting.Balanced.PositiveAverage
public import Lifting.Balanced.PositiveFloor

@[expose] public section

/-! Scalar splitting with an arbitrarily small surcharge on the squared bias. -/
noncomputable section
namespace Balanced.Positive
open Finset Config
open scoped BigOperators
set_option linter.concreteInstances false
variable [cfg : Config]

/-- Cost after charging the common floor to the larger squared bias. -/
def biasCost : ℝ := 1+6*e+4*e^2

private theorem slack {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    Real.sqrt (1 + (1+3*e)*x + e*max x y) * Real.sqrt (1 + (1+3*e)*y + e*max x y) ≤
    Real.sqrt (1 + biasCost*x) * Real.sqrt (1 + biasCost*y) := by
  have he := e0
  have hc : 0 < biasCost := by unfold biasCost; positivity
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have h (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) :
      (1+(1+3*e)*a+e*a)*(1+(1+3*e)*b+e*a) ≤
      (1+biasCost*a)*(1+biasCost*b) := by
    have h1 := mul_le_mul_of_nonneg_left (show a^2 ≤ a by nlinarith)
      (show 0 ≤ e*(1+4*e) by positivity)
    have h2 := mul_le_mul_of_nonneg_right
      (show (1+4*e)*(1+3*e) ≤ biasCost*biasCost by
        unfold biasCost
        exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) hc.le)
      (mul_nonneg ha hb)
    have h3 := mul_le_mul_of_nonneg_right (show 1+3*e ≤ biasCost by
      unfold biasCost; nlinarith) hb
    unfold biasCost at *
    linarith only [h1,h2,h3]
  rcases max_choice x y with hm|hm
  · rw [hm]; exact h x y hx hx' hy
  · rw [hm, mul_comm, mul_comm (1 + biasCost*x)]
    exact h y x hy hy' hx

variable {α β : Type} [Fintype α] [Fintype β] {μ : α → ℝ} {ν : β → ℝ}

omit cfg in
private theorem en_le_one (hμ : Law μ) (s : α → ℝ) (hs : ∀ i, |s i| ≤ 1) :
    en μ s ≤ 1 := by
  refine le_trans ?_ hμ.mass.le
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (hμ.nn i)
    (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hs i) 2)

def radius (μ : α → ℝ) (ν : β → ℝ) (s : α → ℝ) (t : β → ℝ) : ℝ := Real.sqrt (max (en μ s) (en ν t))

theorem normalized_bound (hμ : Law μ) (hν : Law ν) (s : α → ℝ) (t : β → ℝ)
    (hs : ∀ x, |s x| ≤ 1) (ht : ∀ y, |t y| ≤ 1) (b : Bool) :
    let T := radius μ ν s t
    (∑ i, price T b i * (lp μ (part false T s i) *
      lp ν (part true T t i))) ≤
      Real.sqrt (1 + biasCost * en μ s) * Real.sqrt (1 + biasCost * en ν t) := by
  intro T
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hsq : T^2 = max (en μ s) (en ν t) :=
    Real.sq_sqrt ((en_nonneg hμ s).trans (le_max_left _ _))
  have hA := floor_bound hμ s hs hT ((le_max_left _ _).trans hsq.ge : en μ s ≤ T^2)
  have hB := floor_bound hν t ht hT ((le_max_right _ _).trans hsq.ge : en ν t ≤ T^2)
  rw [hsq] at hA hB
  exact (product_bound hμ hν _ _ hT b hA hB).trans
    (slack (en_nonneg hμ s) (en_le_one hμ s hs) (en_nonneg hν t) (en_le_one hν t ht))

/-- A common list with two pointwise price bounds. -/
structure Block (μ : α → ℝ) (ν : β → ℝ) (F : Bool → α → β → ℝ) (C : ℝ) where
  w : Slot → ℝ
  A : Slot → α → ℝ
  B : Slot → β → ℝ
  hw : ∀ i, 0 ≤ w i
  hA : ∀ i x, 0 ≤ A i x
  hB : ∀ i y, 0 ≤ B i y
  eq : ∀ b x y, F b x y = ∑ i, (w i * lit (tag i) b) * (A i x * B i y)
  cost : ∀ b, (∑ i, (gain ^ width1 (tag i) * (w i * lit (tag i) b)) *
    (lp μ (A i) * lp ν (B i))) ≤ C

omit cfg in
private theorem div_control {x y : ℝ} (h : |x| ≤ y) :
    |x / y| ≤ 1 ∧ y * (x / y) = x := by
  rcases ((abs_nonneg _).trans h).eq_or_lt with hz|hy
  · have hx : x = 0 := abs_nonpos_iff.mp (h.trans hz.ge)
    simp [hx]
  rw [abs_div, abs_of_pos hy, mul_div_cancel₀ _ hy.ne']
  exact ⟨(div_le_iff₀ hy).mpr (by simpa using h), rfl⟩

/-- Restore both mean factors. If a mean vanishes, its bias also vanishes. -/
theorem pair_split (hμ : Law μ) (hν : Law ν) (c h : α → ℝ) (m d : β → ℝ)
    (hh : ∀ x, |h x| ≤ c x) (hd : ∀ y, |d y| ≤ m y) :
    Nonempty (Block μ ν (fun b x y => c x * m y + sgn b * h x * d y)
      (lp μ c * lp ν m * (Real.sqrt (1 + biasCost * en (tilt μ c) (ratio h c)) *
        Real.sqrt (1 + biasCost * en (tilt ν m) (ratio d m))))) := by
  let s := ratio h c
  let t := ratio d m
  have hs (x) : |s x| ≤ 1 := (div_control (hh x)).1
  have ht (y) : |t y| ≤ 1 := (div_control (hd y)).1
  let T := radius (tilt μ c) (tilt ν m) s t
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  let f := s
  let g := t
  let A := part false T f
  let B := part true T g
  refine ⟨⟨coeff T, (fun i x => c x * A i x), (fun i y => m y * B i y),
    coeff_nn hT, ?_, ?_, ?_, ?_⟩⟩
  · intro i x
    refine mul_nonneg ((abs_nonneg _).trans (hh x)) (part_nn false hT f hs i x)
  · intro i y
    refine mul_nonneg ((abs_nonneg _).trans (hd y)) (part_nn true hT g ht i y)
  · intro b x y
    have hx : c x * s x = h x := (div_control (hh x)).2
    have hy : m y * t y = d y := (div_control (hd y)).2
    calc
      _ = c x * m y * (1 + sgn b * f x * g y) := by
        unfold f g
        rw [← hx, ← hy]
        ring
      _ = _ := by
        rw [← parts_eq hT, mul_sum]
        apply sum_congr rfl
        intro i _
        unfold A B
        ring
  · intro b
    have hcost := normalized_bound (tilt_law hμ c) (tilt_law hν m) s t hs ht b
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left hcost (mul_nonneg (lp_nonneg hμ c) (lp_nonneg hν m)))
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [lp_restore hμ c (A i), lp_restore hν m (B i)]
    change price T b i * (lp μ c * lp (tilt μ c) (A i) * (lp ν m * lp (tilt ν m) (B i))) =
      lp μ c * lp ν m * (price T b i * (lp (tilt μ c) (A i) * lp (tilt ν m) (B i)))
    ring

end Balanced.Positive

