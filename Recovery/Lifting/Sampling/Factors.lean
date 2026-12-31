import Lifting.Sparse.Gram
import Lifting.Sampling.Orthogonal

/-!
# From a measured amplitude to trace-normalized PSD factors

Separate the rows and columns by the observed labels. Choosing an
orthonormal basis on Bob's side makes the total traces 1 and rank(D).
This works for singular states and for labels of zero probability.
-/
noncomputable section
namespace Arbitrary.Sampling
open Finset Matrix
open Balanced.Swap (Mat frobSq trace_gram)
open scoped MatrixOrder
variable {X Y I J : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {r : ℕ}

private def blockRows (M : Matrix I (Fin r) ℝ) (x : I → X) (a : X) : Matrix I (Fin r) ℝ :=
  Matrix.of fun i t => if x i = a then M i t else 0

private lemma block_trace (M : Matrix I (Fin r) ℝ) (x : I → X) :
    (∑ a, ((blockRows M x a)ᴴ * blockRows M x a).trace) =
      ∑ i, ∑ t, M i t ^ 2 := by
  simp only [trace_gram, frobSq]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp [blockRows, ite_pow]

theorem amplitude_factors (D : Matrix I J ℝ) (x : I → X) (y : J → Y)
    (ht : (∑ i, ∑ j, D i j ^ 2) = 1) :
    ∃ (A : X → Mat (Fin D.rank)) (B : Y → Mat (Fin D.rank)),
      (∀ a, (A a).PosSemidef) ∧ (∀ b, (B b).PosSemidef) ∧
      (∀ a b, (A a * B b).trace = measure D x y a b) ∧
      (∑ a, (A a).trace) = 1 ∧ (∑ b, (B b).trace) = (D.rank : ℝ) := by
  obtain ⟨U,V,hUV,hV,hU⟩ := orthogonal_factorization D
  refine ⟨fun a => (blockRows U x a)ᴴ * blockRows U x a,
    fun b => (blockRows V y b)ᴴ * blockRows V y b,fun _ => posSemidef_conjTranspose_mul_self _,
    fun _ => posSemidef_conjTranspose_mul_self _,?_,?_,?_⟩
  · intro a b
    rw [Sparse.Gram.trace_pair, measure]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hx : x i = a <;> by_cases hy : y j = b <;>
      simp [blockRows,hx,hy,hUV]
  · rw [block_trace]
    simp only [hU,ht]
  · rw [block_trace,sum_comm]
    simp only [sq,hV,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

end Arbitrary.Sampling
