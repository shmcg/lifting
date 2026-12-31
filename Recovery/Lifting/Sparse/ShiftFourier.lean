import Lifting.Sparse.ShiftMoment
import Lifting.Balanced.PositiveFourier

/-! Elementary degree and support facts for sparse shifts. -/
noncomputable section
namespace Arbitrary.Sparse
open Finset
open scoped BigOperators
open Balanced (Word chi fourier)
open Balanced.Swap (inversion DegreeLT)
open Balanced.Positive (orth cutFourier cut_coeff)

variable {n d : ℕ}

lemma walsh_degree {s : Finset (Fin n)} (h : s.card < d) :
    DegreeLT d (chi s) := by
  refine .depends s h _ ?_
  intro x y hxy
  exact prod_congr rfl fun i hi => congrArg Balanced.sgn (hxy i hi)

/-- Keep track of the strict degree convention when multiplying two roots. -/
lemma root_mul_degree {p q : Word n → ℝ} (hp : DegreeLT (d+1) p)
    (hq : DegreeLT (d+1) q) :
    DegreeLT (2*d+1) (fun z => p z * q z) := by
  induction hp with
  | zero => simp only [zero_mul]; exact .zero
  | add _ _ ih ig => simp only [add_mul]; exact .add ih ig
  | smul a _ ih => simp only [mul_assoc]; exact .smul a ih
  | depends s hs f hf =>
    induction hq with
    | zero => simp only [mul_zero]; exact .zero
    | add _ _ ih ig => simp only [mul_add]; exact .add ih ig
    | smul a _ ih => simp only [mul_left_comm (f _) a]; exact .smul a ih
    | depends t ht g hg =>
      refine .depends (s ∪ t) ((card_union_le s t).trans_lt (by omega)) _ ?_
      intro x y h
      rw [hf x y (fun i hi => h i (mem_union_left _ hi)),
          hg x y (fun i hi => h i (mem_union_right _ hi))]

lemma cut_sub_root (f : Word n → ℝ) {q : Word n → ℝ}
    (hq : DegreeLT (d+1) q) :
    (fun z => cutFourier d f z - q z) =
    cutFourier d (fun z => f z - q z) := by
  funext z
  rw [← inversion q z]
  unfold cutFourier
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s.card ≤ d
  · simp only [hs, ↓reduceIte, fourier, sub_mul, expect_sub_distrib]
  · simp only [hs, ↓reduceIte, high_zero hq s (by omega), zero_mul, sub_zero]

lemma walsh_split {s : Finset (Fin n)} (hs : s.card ≤ 2*d) :
    ∃ a b : Finset (Fin n), a.card < d+1 ∧ b.card < d+1 ∧
      ∀ z, chi a z * chi b z = chi s z := by
  obtain ⟨b,hb,hc⟩ := exists_subset_card_eq (min_le_left s.card d)
  refine ⟨s \ b, b, ?_, by omega, fun z => prod_sdiff hb⟩
  rw [card_sdiff_of_subset hb]
  omega

lemma walsh_split_sq {s a b : Finset (Fin n)} (c : ℝ)
    (h : ∀ z, chi a z * chi b z = chi s z) (z : Word n) :
    c * chi s z + |c| =
    (|c|/2) * (chi a z + drawSign c * chi b z)^2 := by
  rw [add_sq, mul_pow (drawSign c), drawSign_sq, walsh_sq, walsh_sq]
  rw [← h z]
  calc
    _ = |c| + |c| * drawSign c * (chi a z * chi b z) := by rw [abs_mul_drawSign]; ring
    _ = _ := by ring

lemma fourier_plus_walsh (p : Word n → ℝ) (s t : Finset (Fin n)) (c : ℝ) :
    fourier (fun z => p z + c * chi s z) t =
      fourier p t + c * (if s = t then 1 else 0) := by
  rw [← orth]
  simp only [fourier, add_mul, mul_assoc, expect_add_distrib, ← mul_expect]

end Arbitrary.Sparse
