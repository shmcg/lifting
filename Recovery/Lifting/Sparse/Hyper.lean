import Lifting.Balanced.PositiveFourier
import Lifting.Balanced.SOSBasic
import Mathlib.Data.Finset.SymmDiff

/-!
# Convolution on the Walsh cube

Parseval in the orientation sign converts products of two shifted frames
to convolution of their Walsh coefficients. A mixed fourth-moment inequality
bounds the squared norm of that convolution in terms of the two spectral
energies with weights 3^|S|.
-/

noncomputable section
namespace Arbitrary.Sparse
open Balanced Finset
open scoped BigOperators symmDiff
variable {n d : ℕ}

theorem chi_symmDiff (R T : Finset (Fin n)) (z : Word n) :
    chi (R ∆ T) z = chi R z * chi T z := by
  have h (S : Finset (Fin n)) :
      chi S z = ∏ i, (if i ∈ S then sgn (z i) else 1) := by
    simp [chi, prod_ite_mem]
  rw [h, h, h, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases a : i ∈ R <;> by_cases b : i ∈ T <;>
    cases c : z i <;> norm_num [mem_symmDiff, a, b, c, sgn]

theorem fourier_mul (f g : Word n → ℝ) (R : Finset (Fin n)) :
    fourier (fun t => f t * g t) R = ∑ T, fourier f (R ∆ T) * fourier g T := by
  have e (t : Word n) : f t * g t * chi R t =
      ∑ T, f t * chi (R ∆ T) t * fourier g T := by
    calc
      _ = f t * (∑ T, fourier g T * chi T t) * chi R t := by rw [Swap.inversion]
      _ = _ := by
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun T _ => ?_
        rw [chi_symmDiff]
        ring
  change (𝔼 t, f t * g t * chi R t) = _
  simp_rw [e]
  rw [expect_sum_comm]
  exact sum_congr rfl fun T _ => (expect_mul _ _ _).symm

theorem fourier_mul_shift (f g : Word n → ℝ) (z : Word n) (R : Finset (Fin n)) :
    fourier (fun t => f t * g (Swap.shift t z)) R =
      ∑ T, fourier f (R ∆ T) * fourier g T * chi T z := by
  rw [fourier_mul f (fun t => g (Swap.shift t z))]
  simp only [Swap.fourier_shift, mul_assoc]

namespace Hyper
open Balanced.Positive

def eval (a : Mask n → ℝ) (t : Word n) : ℝ := ∑ S, a S * chi S t

lemma eval_fourier (a : Mask n → ℝ) (T : Mask n) :
    fourier (eval a) T = a T := by
  unfold fourier eval
  simp only [sum_mul, expect_sum_comm, mul_assoc, ← mul_expect]
  change ∑ S, a S * fourier (chi S) T = _
  simp [orth]

def energy (a : Mask n → ℝ) : ℝ := ∑ S, 3 ^ S.card * (a S)^2

private def low (a : Mask (n+1) → ℝ) (S : Mask n) : ℝ := a (Balanced.Positive.next S)
private def high (a : Mask (n+1) → ℝ) (S : Mask n) : ℝ :=
  a (insert 0 (Balanced.Positive.next S))

private lemma eval_cons (a : Mask (n+1) → ℝ) (b : Bool) (z : Word n) :
    eval a (Fin.cons b z) = eval (low a) z + sgn b * eval (high a) z := by
  have h (s : Mask n) :
      chi (insert 0 (Balanced.Positive.next s)) (Fin.cons b z) = sgn b * chi s z := by
    rw [← shift_chi s b z]
    unfold chi
    rw [prod_insert (not_mem_next _), Fin.cons_zero]
  unfold eval low high
  rw [sum_masks, add_comm, mul_sum]
  simp_rw [shift_chi, h, mul_left_comm (sgn b)]

private lemma energy_cons (a : Mask (n+1) → ℝ) :
    energy a = energy (low a) + 3 * energy (high a) := by
  unfold energy low high
  rw [sum_masks, add_comm, mul_sum]
  have h (s : Mask n) : (Balanced.Positive.next s).card = s.card := card_map _
  simp only [card_insert_of_notMem (not_mem_next _), h, pow_succ', mul_assoc]

private lemma binary (u v r s : ℝ) :
    (𝔼 b, ((u + sgn b * v) * (r + sgn b * s))^2) ≤
      (u*r)^2 + 3*(u*s)^2 + 3*(v*r)^2 + 9*(v*s)^2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  norm_num [sgn]
  linarith only [sq_nonneg (u*s-v*r), sq_nonneg (v*s)]

theorem mixed (a b : Mask n → ℝ) :
    (𝔼 t, (eval a t * eval b t)^2) ≤ energy a * energy b := by
  induction n with
  | zero =>
    simp [eval, chi, energy, Subsingleton.elim (default : Mask 0) ∅, mul_pow]
  | succ n ih =>
    rw [Signed.mean_cons, energy_cons a, energy_cons b]
    simp_rw [eval_cons]
    refine le_trans (expect_le_expect fun z _ => binary _ _ _ _) ?_
    simp only [expect_add_distrib, ← mul_expect]
    linarith only [ih (low a) (low b), ih (low a) (high b),
      ih (high a) (low b), ih (high a) (high b)]

lemma energy_le (a : Mask n → ℝ) (ha : ∀ S, d ≤ S.card → a S = 0) :
    energy a ≤ (3:ℝ)^d * ∑ S, (a S)^2 := by
  unfold energy
  rw [mul_sum]
  refine sum_le_sum fun S _ => ?_
  by_cases hs : d ≤ S.card
  · simp [ha S hs]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (le_of_not_ge hs))
      (sq_nonneg _)

end Hyper

open Hyper in
theorem convolution_bound (a b : Finset (Fin n) → ℝ)
    (ha : ∀ S, d ≤ S.card → a S = 0) (hb : ∀ S, d ≤ S.card → b S = 0) :
    (∑ R, (∑ T, a (R ∆ T) * b T)^2) ≤
      (9 : ℝ)^d * (∑ S, a S ^ 2) * (∑ S, b S ^ 2) := by
  have hp := Swap.parseval (fun t => eval a t * eval b t)
  simp_rw [fourier_mul, eval_fourier] at hp
  rw [hp]
  refine le_trans (mixed _ _) ?_
  calc
    _ ≤ ((3:ℝ)^d * ∑ S, (a S)^2) * ((3:ℝ)^d * ∑ S, (b S)^2) := by
      exact mul_le_mul (energy_le a ha) (energy_le b hb)
        (by unfold energy; positivity) (by positivity)
    _ = _ := by rw [show (9:ℝ) = 3*3 by norm_num, mul_pow]; ring

end Arbitrary.Sparse
