module

public import Lifting.Balanced.Smooth.Switch

@[expose] public section

noncomputable section
namespace SmoothLift.Switch
set_option linter.concreteInstances false
variable [sys : System]
open Matrix
open scoped MatrixOrder
variable {n : ℕ} {J L r : Type} [Fintype J] [Fintype L] [Fintype r]

def stack (F : W n → Matrix J r ℝ) (G : W n → Matrix L r ℝ) :
    W n → Matrix (J ⊕ L) r ℝ :=
  fun x => Matrix.of (Sum.elim (fun i => F x i) (fun i => G x i))

omit [Fintype r] in
lemma gram_stack (F : W n → Matrix J r ℝ) (G : W n → Matrix L r ℝ) :
    gram (stack F G) = gram F + gram G := by
  ext z i j
  simp only [Pi.add_apply, gram, Matrix.add_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, stack, Fintype.sum_sum_type, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr]

omit [Fintype r] in
lemma gram_cut_stack (a b l : ℝ) (F : W n → Matrix J r ℝ) (G : W n → Matrix L r ℝ) :
    gram (cut a b l (stack F G)) = gram (cut a b l F) + gram (cut a b l G) := by
  ext z i j
  simp only [Pi.add_apply, gram, Matrix.add_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, cut, stack, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]

omit [Fintype r] in
lemma tail_stack (a b l : ℝ) (F : W n → Matrix J r ℝ) (G : W n → Matrix L r ℝ) :
    tail a b l (stack F G) = tail a b l F + tail a b l G := by
  funext z
  simp only [tail, gram_stack, gram_cut_stack, Kmat, Pi.add_apply, smul_add,
    Finset.sum_add_distrib]
  abel

end SmoothLift.Switch
