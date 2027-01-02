import Lifting.Balanced.SignedRank

/-! The six-letter circulant accepts differences 0, 1 and 3 modulo 6.
Every pair of columns has a common positive entry. -/
noncomputable section
namespace Balanced
open Finset
open scoped BigOperators

namespace Six

def accepts (x y : Fin 6) : Prop := y-x = 0 ∨ y-x = 1 ∨ y-x = 3
instance (x y : Fin 6) : Decidable (accepts x y) := by unfold accepts; infer_instance

def entry (x y : Fin 6) : ℝ := if accepts x y then 1 else -1

private def integer (x y : Fin 6) : ℤ := if accepts x y then 1 else -1

private lemma cast_integer (x y : Fin 6) : entry x y = (integer x y : ℝ) := by
  unfold entry integer
  split <;> norm_num

lemma row (x : Fin 6) : (𝔼 y, entry x y) = 0 := by
  have h : ∀ x : Fin 6, ∑ y, integer x y = 0 := by decide
  simp only [Fintype.expect_eq_sum_div_card, cast_integer, ← Int.cast_sum, h, Int.cast_zero, zero_div]

lemma col (y : Fin 6) : (𝔼 x, entry x y) = 0 := by
  have h : ∀ y : Fin 6, ∑ x, integer x y = 0 := by decide
  simp only [Fintype.expect_eq_sum_div_card, cast_integer, ← Int.cast_sum, h, Int.cast_zero, zero_div]

end Six

def six : Gadget (Fin 6) (Fin 6) where
  g := Six.entry
  sign := by intro x y; unfold Six.entry; split <;> simp
  row := Six.row
  col := Six.col

theorem six_shared (y z : Fin 6) : ∃ x, six.g x y = 1 ∧ six.g x z = 1 := by
  have h : ∀ y z : Fin 6, ∃ x, Six.accepts x y ∧ Six.accepts x z := by decide
  obtain ⟨x,hy,hz⟩ := h y z
  exact ⟨x, ite_eq_left hy, ite_eq_left hz⟩

theorem six_no_complement (y z : Fin 6) : ¬ ∀ x, six.g x z = -six.g x y := by
  obtain ⟨x,hx,hy⟩ := six_shared y z
  intro h
  specialize h x
  rw [hx,hy] at h
  norm_num at h

theorem six_rank : 2 ≤ (Matrix.of six.g).rank := by
  apply (not_factorable_iff_rank six).mp
  rintro ⟨a,b,_,_,h⟩
  have he : six.g 0 0 * six.g 1 1 = six.g 0 1 * six.g 1 0 := by simp_rw [h]; ring
  change Six.entry 0 0 * Six.entry 1 1 = Six.entry 0 1 * Six.entry 1 0 at he
  simp only [Six.entry, ite_eq_left (show Six.accepts 0 0 by decide),
    ite_eq_left (show Six.accepts 1 1 by decide), ite_eq_left (show Six.accepts 0 1 by decide),
    ite_eq_right (show ¬ Six.accepts 1 0 by decide)] at he
  norm_num at he

end Balanced

