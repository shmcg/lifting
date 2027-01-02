import Lifting.Arbitrary.Low
import Lifting.Arbitrary.Expansion

/-! A fixed exponential weight on the Fourier coefficients implies the
uniform approximation bound by one degree cutoff for all rectangles. -/
noncomputable section
namespace Arbitrary
open scoped BigOperators
open Finset Balanced.Positive
open Balanced (Word chi fourier weightedMass)
open Balanced.Swap (DegreeLT sum_closed)

variable {n : ℕ} {l : ℝ}

lemma cut_degree (d : ℕ) (f : Word n → ℝ) :
    DegreeLT (d+1) (cutFourier d f) := by
  refine sum_closed _ .zero (fun _ _ => DegreeLT.add) univ
    (fun s : Mask n => fun z => if s.card ≤ d then fourier f s * chi s z else 0) ?_
  intro s
  by_cases h : s.card ≤ d
  · simp only [ite_eq_left h]
    refine .smul _ (.depends s (Nat.lt_succ_of_le h) _ ?_)
    intro x y he
    exact prod_congr rfl (fun i hi => congrArg _ (he i hi))
  · simp only [ite_eq_right h]
    exact .zero

lemma cut_error (hl : 1 < l) (d : ℕ) (f : Word n → ℝ) :
    (∑ s, |fourier (fun z => f z - cutFourier d f z) s|) ≤
      weightedMass l f / l^(d+1) := by
  have hl' : 0 < l := by linarith
  rw [le_div_iff₀ (by positivity), mul_comm, mul_sum]
  refine sum_le_sum fun s _ => ?_
  have he : fourier (fun z => f z - cutFourier d f z) s =
      fourier f s - fourier (cutFourier d f) s := by
    simp only [fourier, sub_mul, expect_sub_distrib]
  rw [he, cut_coeff]
  split
  · rw [sub_self, abs_zero, mul_zero]
    positivity
  · next h =>
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl.le (Nat.lt_of_not_ge h))
      (abs_nonneg _)

private lemma boolean_sqrt_le_one {α : Type} [Fintype α] [Nonempty α] (u : α → ℝ)
    (hu : ∀ x, u x = 0 ∨ u x = 1) : √(𝔼 x, u x^2) ≤ 1 := by
  apply Real.sqrt_le_one.mpr
  refine le_trans (expect_le_expect (g := fun _ => 1) ?_) (Fintype.expect_const _).le
  intro x _
  rcases hu x with h|h <;> simp [h]

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {G : Gadget X Y}

theorem low_of_signed (hl : 1 < l) (hs : SignedRecovery G l) : Low G := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt 64 hl
  refine ⟨d+1, ?_⟩
  intro n u v hu hv
  let f := profile G (fun x y => u x * v y)
  refine ⟨cutFourier d f, cut_degree _ _, fun z =>
    (abs_le_fourier (fun w => f w - cutFourier d f w) z).trans ((cut_error hl d f).trans ?_)⟩
  have hb : weightedMass l f ≤ 1 :=
    (hs n u v).trans ((mul_le_of_le_one_left (Real.sqrt_nonneg _)
      (boolean_sqrt_le_one u hu)).trans (boolean_sqrt_le_one v hv))
  have ht : 64 ≤ l^(d+1) := hd.le.trans (pow_le_pow_right₀ hl.le (Nat.le_succ _))
  exact div_le_div₀ (by norm_num) hb (by norm_num) ht

end Arbitrary
