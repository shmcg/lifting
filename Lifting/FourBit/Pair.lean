module

public import Lifting.Balanced.PositiveDefs
public import Lifting.FourBit.Selector

/-! # The symmetric four-bit pairing

Choose the orientation and the address independently and uniformly. On one
side take a Walsh coefficient and on the other take the contrast of two
opposite columns. Transposing the selector exchanges the two orientations.
-/

@[expose] public section
noncomputable section
namespace FourBit.Positive
open Finset
open scoped BigOperators

namespace Selector

def means (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![𝔼 i, u i, 𝔼 i, u i, (u 0 + u 3)/2, (u 1 + u 2)/2]

def biases (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(u 2 + u 3 - u 0 - u 1)/4, (u 1 + u 3 - u 0 - u 2)/4,
    (u 0 - u 3)/2, (u 1 - u 2)/2]

theorem dom (i : Fin 4) (u : Fin 4 → ℝ) (hu : ∀ j, 0 ≤ u j) :
    |biases u i| ≤ means u i := by
  fin_cases i <;> norm_num [biases, means, Fintype.expect_eq_sum_div_card,
    Fin.sum_univ_four, abs_le] <;> constructor <;> linarith [hu 0,hu 1,hu 2,hu 3]

/-- The exact slack is a nonnegative multiple of the squared parity coefficient. -/
theorem energy (u : Fin 4 → ℝ) (a : ℝ) (ha : 1 ≤ a) :
    (∑ i, 1/4 * ((means u i)^2 + a * (biases u i)^2)) ≤
      (𝔼 i, u i)^2 + a * (3/4) * ((𝔼 i, (u i)^2) - (𝔼 i, u i)^2) := by
  apply sub_nonneg.mp
  have he : 0 ≤ (3*a-2)/4 * ((u 0 - u 1 - u 2 + u 3)/4)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  refine he.trans_eq ?_
  norm_num [means, biases, Fintype.expect_eq_sum_div_card, Fin.sum_univ_four]
  ring

def swap : Fin 4 → Fin 4 := ![2,3,0,1]

end Selector

open Selector

/-- A four-term pairing with contraction 3/4 for both players. -/
def pairing : Balanced.Positive.Pairing SOSLift.selector (Fin 4) (3/4) where
  w _ := 1/4
  nn _ := by norm_num
  A := ⟨fun i u => means u i, fun i u => biases u i, dom, fun u a _ ha => energy u a ha⟩
  B := {
    m := fun i u => means u (swap i)
    d := fun i u => biases u (swap i)
    dom := fun i => dom (swap i)
    energy := by
      intro u a _ ha
      refine le_trans (le_of_eq ?_) (energy u a ha)
      simp [Fin.sum_univ_four, swap]
      ring
  }
  eq := by
    intro u v b
    cases b <;> simp +decide [SOSLift.selector, SOSLift.Gadget.bit, Balanced.sgn, means, biases, swap,
      Fintype.expect_eq_sum_div_card, Fin.sum_univ_four] <;> ring

end FourBit.Positive
