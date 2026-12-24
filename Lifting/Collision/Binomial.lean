module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The occupancy identity for ordinary PSD rank

For an integer occupancy, the scaled collision count minus the capacity deficit
is a sum of squared deviations, each weighted by a binomial coefficient.
The proof telescopes the successive ratios of binomial coefficients.
-/

public section
namespace Collision
open Finset

private theorem choose_next (a r : ℕ) :
    (a.choose (r+1) : ℝ) * ((r:ℝ)+1) = a.choose r * ((a:ℝ)-r) := by
  by_cases h : r ≤ a
  · simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] using
      congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_succ_right_eq a r)
  · simp [Nat.choose_eq_zero_of_lt (show a < r by omega),
      Nat.choose_eq_zero_of_lt (show a < r+1 by omega)]

private theorem ratio_step (a k r : ℕ) (hr : r < k) :
    (a.choose (r+1):ℝ) / k.choose (r+1) - (a.choose r:ℝ) / k.choose r =
    (1 / ((k.choose r:ℝ) * (k-r:ℝ))) * (a-k:ℝ) * a.choose r := by
  have hs : (r:ℝ)+1 ≠ 0 := by positivity
  have hd : (k:ℝ)-r ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hr).ne'
  rw [← mul_div_mul_right _ _ hs, choose_next, choose_next,
    ← mul_div_mul_right (a.choose r:ℝ) (k.choose r:ℝ) hd, div_sub_div_same]
  ring

/-- A nonnegative weighted square certificate for the surplus of a hole
above its contribution to the pigeonhole count. The weight at level `r`
is the reciprocal of `k * choose (k-1) r`. -/
theorem occupancy_identity (k : ℕ) (hk : 0 < k) :
    ∃ c : Fin k → ℝ, (∀ r, 0 ≤ c r) ∧ ∀ a : ℕ,
      ((k:ℝ)+1) * a.choose (k+1) - ((a:ℝ)-k) =
        ∑ r : Fin k, c r * ((a:ℝ)-k)^2 * (a.choose r.val : ℝ) := by
  let c (r : ℕ) : ℝ := 1 / (((k-1).choose r:ℝ) * k)
  refine ⟨fun r => c r, ?_, fun a => ?_⟩
  · intro r
    unfold c
    positivity
  let f (r : ℕ) : ℝ := (a.choose r:ℝ) / k.choose r
  calc
    _ = ((a:ℝ)-k) * (f k - f 0) := by
      simp only [f, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, div_one]
      rw [mul_comm ((k:ℝ)+1), choose_next]
      ring
    _ = ((a:ℝ)-k) * ∑ r ∈ range k, (f (r+1) - f r) := by rw [sum_range_sub]
    _ = ∑ r ∈ range k, c r * ((a:ℝ)-k)^2 * a.choose r := by
      rw [mul_sum]
      refine sum_congr rfl fun r hr => ?_
      have h := Nat.choose_mul_succ_eq (k-1) r
      rw [Nat.sub_add_cancel hk] at h
      have h' : ((k-1).choose r:ℝ) * k = (k.choose r:ℝ) * (k-r:ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_sub (mem_range.mp hr).le] using
          congrArg (fun n : ℕ => (n:ℝ)) h
      unfold f c
      rw [ratio_step a k r (mem_range.mp hr), h']
      ring
    _ = _ := (Fin.sum_univ_eq_sum_range
      (fun r => c r * ((a:ℝ)-k)^2 * a.choose r) k).symm

end Collision
