module

public import Lifting.Balanced.Smooth.SwitchGram
public import Lifting.Balanced.Smooth.SwitchOps
public import Lifting.Balanced.Smooth.Polar

@[expose] public section

/-! Matrix estimates for the actual discarded Gram matrices of the switch. -/

noncomputable section
namespace SmoothLift.Switch
set_option linter.concreteInstances false
variable [sys : System]
open Matrix Finset
open scoped MatrixOrder

variable {n : ℕ} {j r : Type} [Fintype j] [Fintype r] {a b L : ℝ}

omit [Fintype j] [Fintype r] in
lemma piece_add (a b : ℝ) (F G : W n → Matrix j r ℝ) (z : W n) (u : R n) :
    piece a b (F + G) z u = piece a b F z u + piece a b G z u := by
  simp only [piece, Transfer.frame, Pi.add_apply, smul_add, Finset.sum_add_distrib]

omit [Fintype r] in
lemma tail_add (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (F G : W n → Matrix j r ℝ) :
    tail a b L (F + G) ≤ tail a b L F + tail a b L F + (tail a b L G + tail a b L G) := by
  intro z
  simp only [Pi.add_apply, tail_eq ha hab hb, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  rw [piece_add]
  exact Polar.gram_add _ _

omit [Fintype j] [Fintype r] in
lemma piece_constant_zero (a b : ℝ) (M : Matrix j r ℝ) (z : W n)
    (u : R n) (hu : 0 < count u) :
    piece a b (fun _ => M) z u = 0 := by
  have hex : ∃ i, u i ≠ none := by
    by_contra! h
    simp only [count, h, flag, sum_const_zero, lt_self_iff_false] at hu
  obtain ⟨i,hi⟩ := hex
  unfold piece Transfer.frame
  rw [← Finset.sum_smul]
  suffices h : ∑ x, opAll a b z u x = 0 by rw [h, zero_smul]
  unfold opAll
  rw [← Fintype.prod_sum (fun i => op (a/b) (z i) (u i))]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp hi
  simp only [hx, op, row, ← Finset.mul_sum, Finset.sum_sub_distrib, k_total, Finset.sum_ite_eq',
    mem_univ, ite_true, sub_self, mul_zero]

omit [Fintype r] in
lemma tail_constant (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (hL : 0 ≤ L) (M : Matrix j r ℝ) :
    tail (n := n) a b L (fun _ => M) = 0 := by
  funext z
  rw [tail_eq ha hab hb]
  refine Finset.sum_eq_zero fun u hu => ?_
  have hp := hL.trans_lt (lt_of_not_ge (mem_filter.mp hu).2)
  rw [piece_constant_zero a b M z u hp, Matrix.mul_zero]

end SmoothLift.Switch
