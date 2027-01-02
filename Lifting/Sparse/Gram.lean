import Lifting.Sparse.Hyper
import Lifting.Balanced.SOSGram
import Lifting.Arbitrary.Noise

/-!
# Fourier price of the product of two polynomial frames

The coefficient of the shifted product at the auxiliary Walsh index U
is a polynomial in the shift. Its T-coefficient is an inner product
of row Fourier coefficients at U ∆ T and T. This permits Cauchy--Schwarz
on the common column index before the scalar convolution estimate.
-/

noncomputable section
namespace Arbitrary.Sparse
open Finset Matrix
open Balanced (Word fourier chi)
open Balanced.Swap (DegreeLT shift frobSq trace_gram sum_closed parseval)
open scoped BigOperators symmDiff

variable {n d : ℕ} {J K R : Type} [Fintype J] [Fintype K] [Fintype R]

namespace Gram

abbrev Mask (n : ℕ) := Finset (Fin n)

def coeff (F : Word n → Matrix J R ℝ) (i : J) (S : Mask n) (k : R) : ℝ :=
  fourier (fun t => F t i k) S

def size (F : Word n → Matrix J R ℝ) (i : J) (S : Mask n) : ℝ :=
  Real.sqrt (∑ k, coeff F i S k ^ 2)

def cross (F : Word n → Matrix J R ℝ) (H : Word n → Matrix K R ℝ)
    (i : J) (j : K) (U T : Mask n) : ℝ :=
  ∑ k, coeff F i (U ∆ T) k * coeff H j T k

def root (F : Word n → Matrix J R ℝ) (H : Word n → Matrix K R ℝ)
    (i : J) (j : K) (U : Mask n) : Word n → ℝ :=
  Hyper.eval (cross F H i j U)

omit [Fintype J] in
lemma high_size (F : Word n → Matrix J R ℝ)
    (hF : ∀ i k, DegreeLT d (fun t => F t i k)) (i : J)
    (S : Mask n) (hs : d ≤ S.card) : size F i S = 0 := by
  unfold size coeff
  simp [fun k => high_zero (hF i k) S hs]

lemma size_energy (F : Word n → Matrix J R ℝ) :
    (∑ i, ∑ S, size F i S ^ 2) = 𝔼 t, frobSq (F t) := by
  simp only [frobSq, expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h (S : Mask n) : size F i S ^ 2 = ∑ k, coeff F i S k ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => parseval (fun t => F t i k)

omit [Fintype J] [Fintype K] in
lemma root_degree (F : Word n → Matrix J R ℝ) (H : Word n → Matrix K R ℝ)
    (hH : ∀ j k, DegreeLT d (fun t => H t j k)) (i : J) (j : K) (U : Mask n) :
    DegreeLT d (root F H i j U) := by
  unfold root Hyper.eval
  refine sum_closed _ .zero (fun _ _ => DegreeLT.add) univ
    (fun T => fun z => cross F H i j U T * chi T z) ?_
  intro T
  by_cases ht : T.card < d
  · refine .smul _ (.depends T ht _ ?_)
    intro x y he
    exact prod_congr rfl fun k hk => congrArg _ (he k hk)
  · have hz : cross F H i j U T = 0 := by
      unfold cross coeff
      simp [fun k => high_zero (hH j k) T (le_of_not_gt ht)]
    simp only [hz, zero_mul]
    exact .zero

omit [Fintype J] [Fintype K] in
lemma root_fourier (F : Word n → Matrix J R ℝ) (H : Word n → Matrix K R ℝ)
    (i : J) (j : K) (U : Mask n) (z : Word n) :
    root F H i j U z =
      fourier (fun t => ∑ k, F t i k * H (shift t z) j k) U := by
  have e : fourier (fun t => ∑ k, F t i k * H (shift t z) j k) U =
      ∑ k, fourier (fun t => F t i k * H (shift t z) j k) U := by
    simp only [fourier, Finset.sum_mul, expect_sum_comm]
  rw [e]
  have h (k : R) := fourier_mul_shift (fun t => F t i k) (fun t => H t j k) z U
  simp_rw [h]
  unfold root Hyper.eval cross coeff
  simp only [Finset.sum_mul]
  exact sum_comm

lemma trace_pair (A : Matrix J R ℝ) (B : Matrix K R ℝ) :
    (Aᴴ * A * (Bᴴ * B)).trace = ∑ i, ∑ j, (∑ k, A i k * B j k)^2 := by
  have eq : B * (Aᴴ * A * Bᴴ) = (A * Bᴴ)ᴴ * (A * Bᴴ) := by
    simp [Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle', eq, trace_gram]
  simp only [frobSq, Matrix.mul_apply, conjTranspose_apply, star_trivial]

lemma roots_eq (F : Word n → Matrix J R ℝ) (H : Word n → Matrix K R ℝ) (z : Word n) :
    (𝔼 t, ((F t)ᴴ * F t * ((H (shift t z))ᴴ * H (shift t z))).trace) =
    ∑ i, ∑ j, ∑ U, (root F H i j U z)^2 := by
  simp only [trace_pair, expect_sum_comm, root_fourier]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    (parseval (fun t => ∑ k, F t i k * H (shift t z) j k)).symm

omit [Fintype J] [Fintype K] in
lemma single (F : Word n → Matrix J R ℝ) (H : Word n → Matrix K R ℝ)
    (i : J) (j : K) (U T : Mask n) :
    |fourier (root F H i j U) T| ≤ size F i (U ∆ T) * size H j T := by
  rw [root, Hyper.eval_fourier, cross, size, size, ← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact sum_mul_sq_le_sq_mul_sq univ (coeff F i (U ∆ T)) (coeff H j T)

omit [Fintype J] [Fintype K] in
lemma row_bound (F : Word n → Matrix J R ℝ) (H : Word n → Matrix K R ℝ)
    (hF : ∀ i k, DegreeLT d (fun t => F t i k))
    (hH : ∀ j k, DegreeLT d (fun t => H t j k)) (i : J) (j : K) :
    (∑ U, (∑ T, |fourier (root F H i j U) T|)^2) ≤
      (9 : ℝ)^d * (∑ S, size F i S ^ 2) * (∑ S, size H j S ^ 2) := by
  refine le_trans ?_ (convolution_bound _ _ (high_size F hF i) (high_size H hH j))
  refine sum_le_sum fun U _ => pow_le_pow_left₀ (by positivity) ?_ _
  exact sum_le_sum fun T _ => single F H i j U T

lemma roots_bound (F : Word n → Matrix J R ℝ) (H : Word n → Matrix K R ℝ)
    (hF : ∀ i k, DegreeLT d (fun t => F t i k))
    (hH : ∀ j k, DegreeLT d (fun t => H t j k)) :
    (∑ i, ∑ j, ∑ U, (∑ T, |fourier (root F H i j U) T|)^2) ≤
      (9 : ℝ)^d * (𝔼 t, frobSq (F t)) * (𝔼 t, frobSq (H t)) := by
  rw [← size_energy F, ← size_energy H, Finset.mul_sum _ _ ((9:ℝ)^d), Finset.sum_mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => row_bound F H hF hH i j

end Gram

/-- Decompose the average of two shifted Gram matrices into squares
with a bound on the sum of squared root Fourier norms. -/
theorem gram_roots (F : Word n → Matrix J R ℝ) (H : Word n → Matrix K R ℝ)
    (hF : ∀ i k, DegreeLT d (fun t => F t i k))
    (hH : ∀ j k, DegreeLT d (fun t => H t j k)) :
    ∃ (I : Type) (_ : Fintype I) (p : I → Word n → ℝ),
      (∀ i, DegreeLT d (p i)) ∧
      (∀ z, (𝔼 t, ((F t)ᴴ * F t * ((H (shift t z))ᴴ * H (shift t z))).trace) =
        ∑ i, (p i z)^2) ∧
      (∑ i, (∑ s, |fourier (p i) s|)^2) ≤
        (9 : ℝ)^d * (𝔼 t, frobSq (F t)) * (𝔼 t, frobSq (H t)) := by
  refine ⟨J × K × Gram.Mask n, inferInstance,
    fun x => Gram.root F H x.1 x.2.1 x.2.2, fun x => Gram.root_degree F H hH _ _ _, ?_, ?_⟩
  · intro z
    simp only [Fintype.sum_prod_type]
    exact Gram.roots_eq F H z
  · simp only [Fintype.sum_prod_type]
    exact Gram.roots_bound F H hF hH

end Arbitrary.Sparse
