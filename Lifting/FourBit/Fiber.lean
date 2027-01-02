module

public import Mathlib.Algebra.BigOperators.Field
public import Lifting.FourBit.Positive

/-!
# Uniform fibers of the four-bit gadget

For each choice of the columns, sampling the rows takes one independent
fair bit per coordinate. The resulting conditional average agrees with the
balanced profile used in the positive expansion.
-/

@[expose] public section
noncomputable section
namespace FourBit.Positive
open Finset
open scoped BigOperators
variable {n : ℕ}

def word (x y : Side n) : Word n := fun i => bit (x i) (y i)

def sampleWord (y : Side n) (z e : Word n) : Side n := fun i => sample (y i) (z i) (e i)

theorem word_sampleWord (y : Side n) (z e : Word n) : word (sampleWord y z e) y = z := by
  funext i
  exact bit_sample _ _ _

theorem sum_fiber (f : Side n → ℝ) (y : Side n) (z : Word n) :
    (∑ x, if word x y = z then f x else 0) = ∑ e, f (sampleWord y z e) :=
  SOSLift.Gadget.sum_fiber f y z

/-- Each output has exactly `8 ^ n` preimages. -/
theorem fiber_size (z : Word n) :
    (∑ y : Side n, ∑ x : Side n, if word x y = z then (1 : ℝ) else 0) = 8 ^ n := by
  simp_rw [sum_fiber (fun _ => (1 : ℝ))]
  simp [Word, Side, ← mul_pow]
  norm_num

theorem prof_eq_sample (M : Side n → Side n → ℝ) (z : Word n) :
    prof M z = 𝔼 y, 𝔼 e, M (sampleWord y z e) y :=
  congrFun (SOSLift.profile_eq_fiber M) z

/-- The profile is the ordinary uniform conditional mean on each output fiber. -/
theorem prof_eq_fiber (M : Side n → Side n → ℝ) (z : Word n) :
    prof M z = (∑ y, ∑ x, if word x y = z then M x y else 0) / 8 ^ n := by
  rw [prof_eq_sample]
  simp_rw [fun y => sum_fiber (fun x => M x y) y z]
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div, div_div,
    Word, Side, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  norm_num [← mul_pow]

theorem fiber_left_inverse (f : Word n → ℝ) (z : Word n) :
    prof (fun x y => f (word x y)) z = f z := by
  rw [prof_eq_sample]
  simp [word_sampleWord]

end FourBit.Positive
