module

public import Lifting.FourBit.Split
public import Lifting.FourBit.Pair
public import Lifting.FourBit.Uniform
public import Lifting.FourBit.Fiber

/-!
# Positive recovery for the four-bit gadget

The conditional first-coordinate average is the mean of two blocks. Join
their lists and use the two-address norm estimate to close the local step.
The resulting expansion is simultaneous in all outputs.
-/

@[expose] public section
noncomputable section
namespace FourBit.Positive
open Finset
open scoped BigOperators

variable {n : ℕ}

private theorem join (u v : Side (n+1) → ℝ)
    {F G : Bool → Side n → Side n → ℝ} {C D : ℝ}
    (L : Block (unif (Side n)) F C) (R : Block (unif (Side n)) G D)
    (he : ∀ b x y, head (fun r t => u r * v t) b x y = (F b x y + G b x y) / 2)
    (hc : (C+D)/2 ≤ budget (n+1) u * budget (n+1) v) :
    Nonempty (Split gain budget u v) := by
  refine ⟨⟨Slot ⊕ Slot, inferInstance, Sum.elim tag tag, (fun i => Sum.elim L.w R.w i / 2),
    Sum.elim L.A R.A, Sum.elim L.B R.B, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro (i|i)
    · exact div_nonneg (L.hw i) (by norm_num)
    · exact div_nonneg (R.hw i) (by norm_num)
  · rintro (i|i)
    · exact L.hA i
    · exact R.hA i
  · rintro (i|i)
    · exact L.hB i
    · exact R.hB i
  · intro b x y
    rw [he, L.eq, R.eq, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, div_mul_eq_mul_div, ← sum_div, add_div]
  · intro b
    refine le_trans ?_ hc
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, div_mul_eq_mul_div, ← mul_div_assoc, ← sum_div,
      ← add_div]
    exact div_le_div_of_nonneg_right (add_le_add (L.cost b) (R.cost b)) (by norm_num)

private theorem diff_le_half {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |diff x y| ≤ half x y := by
  rw [abs_le]
  unfold diff half
  constructor <;> linarith

/-- The uniform one-coordinate inequality, with no assumption on suffix length. -/
theorem step : Step gain budget := by
  intro n u v hu hv
  have hμ := unif_law (Side n)
  have hu' (x i) : 0 ≤ slices u x i := hu _
  have hv' (x i) : 0 ≤ slices v x i := hv _
  obtain ⟨L⟩ := pair_split hμ (mean ∘ slices u) (left ∘ slices u)
    (fun x => half (slices v x 0) (slices v x 3)) (fun x => diff (slices v x 0) (slices v x 3))
    (fun x => (nonneg_ratios (hu' x)).1) (fun x => diff_le_half (hv' x 0) (hv' x 3))
  obtain ⟨R⟩ := pair_split hμ (mean ∘ slices u) (right ∘ slices u)
    (fun x => half (slices v x 1) (slices v x 2)) (fun x => diff (slices v x 1) (slices v x 2))
    (fun x => (nonneg_ratios (hu' x)).2) (fun x => diff_le_half (hv' x 1) (hv' x 2))
  apply join u v L R
  · intro b x y
    exact pairing (slices u x) (slices v y) b
  · rw [← whole_slices, ← whole_slices]
    exact pair_bound hμ (slices u) (slices v) hu' hv'

/-- A single nonnegative expansion with the uniform probability Lp budget. -/
theorem recovery (u v : Side n → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    Nonempty (Expansion (prof (fun x y => u x * v y)) gain (budget n u * budget n v)) :=
  tensorize gain (le_trans zero_le_one gain_gt.le) budget budget_zero step n u v hu hv

/-- Collect all occurrences of each partial assignment. This does not use the
output word, so the coefficients work simultaneously on all fibers. -/
theorem collect {f : Word n → ℝ} {γ C : ℝ} (E : Expansion f γ C) :
    ∃ c : Cube n → ℝ, (∀ a, 0 ≤ c a) ∧ (∀ z, f z = ∑ a, c a * hit a z) ∧
      ∀ z, (∑ a, γ ^ width a * (c a * hit a z)) ≤ C := by
  let := E.fin
  let c (a : Cube n) := ∑ i, if E.cube i = a then E.coeff i else 0
  have h (g : Cube n → ℝ) : (∑ a, c a * g a) = ∑ i, E.coeff i * g (E.cube i) := by
    simp only [c, sum_mul]
    rw [sum_comm]
    simp [ite_mul]
  refine ⟨c, fun a => sum_nonneg (fun i _ => ?_), fun z =>
    (E.exact_sum z).trans (h (fun a => hit a z)).symm, fun z => ?_⟩
  · split
    · exact E.nn i
    · exact le_rfl
  · simp_rw [mul_left_comm (γ ^ width _) (c _) (hit _ z)]
    rw [h (fun a => γ ^ width a * hit a z)]
    simpa only [mul_left_comm (γ ^ width _) (E.coeff _) (hit _ z)] using E.bound z

/-- The positive recovery theorem, including the exact uniform fiber mean,
the pointwise Lp price and the comparison to normalized L2 norms. -/
theorem positiveRecovery (u v : Side n → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    ∃ c : Cube n → ℝ, (∀ a, 0 ≤ c a) ∧
      (∀ z, (∑ y, ∑ x, if word x y = z then u x * v y else 0) / 8 ^ n =
        ∑ a, c a * hit a z) ∧
      (∀ z, (∑ a, gain ^ width a * (c a * hit a z)) ≤ budget n u * budget n v) ∧
      budget n u * budget n v ≤ Real.sqrt (𝔼 x, u x ^ 2) * Real.sqrt (𝔼 y, v y ^ 2) := by
  obtain ⟨c, hc, he, hb⟩ := collect (recovery u v hu hv).some
  exact ⟨c, hc, fun z => (prof_eq_fiber (fun x y => u x * v y) z).symm.trans (he z),
    hb, budget_mul_le_l2 u v⟩

end FourBit.Positive
