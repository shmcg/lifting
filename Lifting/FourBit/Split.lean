module

public import Lifting.FourBit.Average
public import Lifting.FourBit.Floor
public import Lifting.FourBit.Cost

/-!
# A split for a pair of opposite columns

We first factor the normalized expression 1 ± st on two arbitrary finite
probability spaces with the same underlying type. Each column pair gets its
own two tilted laws. Multiplying back by the means restores the original
law and charges exactly the product of their norms.
-/

@[expose] public section
noncomputable section
namespace FourBit.Positive
open Finset

private theorem slack {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    Real.sqrt (1 + 1.76*x + 0.001*max x y) * Real.sqrt (1 + 0.94*y + 0.001*max x y) ≤
    Real.sqrt (1 + 1.8*x) * Real.sqrt (1 + 0.95*y) := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rcases max_choice x y with h|h <;> rw [h] <;>
    nlinarith [mul_nonneg hx hy, mul_nonneg hx (sub_nonneg.mpr hx'),
      mul_nonneg hy (sub_nonneg.mpr hy')]

variable {α : Type} [Fintype α] {μ ν : α → ℝ}

private theorem en_le_one (hμ : Law μ) (s : α → ℝ) (hs : ∀ i, |s i| ≤ 1) :
    en μ s ≤ 1 := by
  refine le_trans ?_ hμ.mass.le
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (hμ.nn i)
    (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hs i) 2)

def radius (μ ν s t : α → ℝ) : ℝ := Real.sqrt (max (en μ s) (en ν t))

theorem normalized_bound (hμ : Law μ) (hν : Law ν) (s t : α → ℝ)
    (hs : ∀ x, |s x| ≤ 1) (ht : ∀ y, |t y| ≤ 1) (b : Bool) :
    let T := radius μ ν s t
    (∑ i, price T b i * (lp μ (part false T (fun x => 11/10 * s x) i) *
      lp ν (part true T (fun y => 10/11 * t y) i))) ≤
      Real.sqrt (1 + 1.8 * en μ s) * Real.sqrt (1 + 0.95 * en ν t) := by
  intro T
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hsq : T^2 = max (en μ s) (en ν t) :=
    Real.sq_sqrt ((en_nonneg hμ s).trans (le_max_left _ _))
  have hA := floor_bound hμ s hs hT ((le_max_left _ _).trans hsq.ge : en μ s ≤ T^2)
    (M := 11/10) (C := 1.76) (.inl ⟨rfl,rfl⟩)
  have hB := floor_bound hν t ht hT ((le_max_right _ _).trans hsq.ge : en ν t ≤ T^2)
    (M := 10/11) (C := 0.94) (.inr ⟨rfl,rfl⟩)
  rw [hsq] at hA hB
  exact (product_bound hμ hν _ _ hT b hA hB).trans
    (slack (en_nonneg hμ s) (en_le_one hμ s hs) (en_nonneg hν t) (en_le_one hν t ht))

/-- A common list with two pointwise price bounds. -/
structure Block (μ : α → ℝ) (F : Bool → α → α → ℝ) (C : ℝ) where
  w : Slot → ℝ
  A : Slot → α → ℝ
  B : Slot → α → ℝ
  hw : ∀ i, 0 ≤ w i
  hA : ∀ i x, 0 ≤ A i x
  hB : ∀ i y, 0 ≤ B i y
  eq : ∀ b x y, F b x y = ∑ i, (w i * lit (tag i) b) * (A i x * B i y)
  cost : ∀ b, (∑ i, (gain ^ width1 (tag i) * (w i * lit (tag i) b)) *
    (lp μ (A i) * lp μ (B i))) ≤ C

private theorem div_control {x y : ℝ} (h : |x| ≤ y) :
    |x / y| ≤ 1 ∧ y * (x / y) = x := by
  rcases ((abs_nonneg _).trans h).eq_or_lt with hz|hy
  · have hx : x = 0 := abs_nonpos_iff.mp (h.trans hz.ge)
    simp [hx]
  rw [abs_div, abs_of_pos hy, mul_div_cancel₀ _ hy.ne']
  exact ⟨(div_le_iff₀ hy).mpr (by simpa using h), rfl⟩

/-- Restore both mean factors. If a mean vanishes, its bias also vanishes. -/
theorem pair_split (hμ : Law μ) (c h m d : α → ℝ)
    (hh : ∀ x, |h x| ≤ c x) (hd : ∀ y, |d y| ≤ m y) :
    Nonempty (Block μ (fun b x y => c x * m y + signVal b * h x * d y)
      (pairCost μ c h m d)) := by
  let s := ratio h c
  let t := ratio d m
  have hs (x) : |s x| ≤ 1 := (div_control (hh x)).1
  have ht (y) : |t y| ≤ 1 := (div_control (hd y)).1
  let T := radius (tilt μ c) (tilt μ m) s t
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  let f := fun x => 11/10 * s x
  let g := fun y => 10/11 * t y
  let A := part false T f
  let B := part true T g
  refine ⟨⟨coeff T, (fun i x => c x * A i x), (fun i y => m y * B i y),
    coeff_nn hT, ?_, ?_, ?_, ?_⟩⟩
  · intro i x
    refine mul_nonneg ((abs_nonneg _).trans (hh x)) (part_nn false hT f ?_ i x)
    intro z
    dsimp only [f]
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 11/10)]
    exact mul_le_of_le_one_right (by norm_num) (hs z)
  · intro i y
    refine mul_nonneg ((abs_nonneg _).trans (hd y)) (part_nn true hT g ?_ i y)
    intro z
    dsimp only [g]
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 10/11)]
    exact mul_le_of_le_one_right (by norm_num) (ht z)
  · intro b x y
    have hx : c x * s x = h x := (div_control (hh x)).2
    have hy : m y * t y = d y := (div_control (hd y)).2
    calc
      _ = c x * m y * (1 + signVal b * f x * g y) := by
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
    have hcost := normalized_bound (tilt_law hμ c) (tilt_law hμ m) s t hs ht b
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left hcost (mul_nonneg (lp_nonneg hμ c) (lp_nonneg hμ m)))
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [lp_restore hμ c (A i), lp_restore hμ m (B i)]
    change price T b i * (lp μ c * lp (tilt μ c) (A i) * (lp μ m * lp (tilt μ m) (B i))) =
      lp μ c * lp μ m * (price T b i * (lp (tilt μ c) (A i) * lp (tilt μ m) (B i)))
    ring

end FourBit.Positive
