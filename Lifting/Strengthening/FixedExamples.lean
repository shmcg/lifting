import Lifting.Strengthening.FixedCorollary
import Lifting.Strengthening.FixedFactor

/-! Concrete approximation thresholds for signed three-variable XOR and OR.
The odd-parity class is pairwise uniform and misses the unique falsifying
input of OR. All counts below are direct finite computations. -/
noncomputable section
namespace Arbitrary.Fixed
open Finset
open scoped BigOperators
open Balanced (Word)

def xor3 (z : Word 3) : Bool := z 0 ^^ z 1 ^^ z 2

def sat3 (z : Word 3) : Bool := z 0 || z 1 || z 2

private def mark (P : Word 3 → Bool) (z : Word 3) : ℕ := if P z then 1 else 0

private lemma count_xor : (∑ z, mark xor3 z) = 4 := by decide +kernel

private lemma count_sat : (∑ z, mark sat3 z) = 7 := by decide +kernel

private lemma count_one : ∀ (i : Fin 3) (a : Bool),
    (∑ z : Word 3, if z i = a then mark xor3 z else 0) = 2 := by decide +kernel

private lemma count_two : ∀ (i j : Fin 3), i ≠ j → ∀ (a b : Bool),
    (∑ z : Word 3, if z i = a ∧ z j = b then mark xor3 z else 0) = 1 := by decide +kernel

private lemma density_eq (P : Word 3 → Bool) :
    density P = (∑ z, mark P z : ℕ) / (8:ℝ) := by
  rw [density,Fintype.expect_eq_sum_div_card]
  norm_num [mark,Word,Fintype.card_fun]

lemma density_xor3 : density xor3 = 1/2 := by rw [density_eq,count_xor]; norm_num

lemma density_sat3 : density sat3 = 7/8 := by rw [density_eq,count_sat]; norm_num

private lemma support (P : Word 3 → Bool) (hp : ∀ z, P z = false → xor3 z = false) :
    SupportsPairwiseUniform P := by
  refine ⟨fun z => mark xor3 z / (4:ℝ),fun _ => by positivity,?_,?_,?_,?_⟩
  · rw [← sum_div,← Nat.cast_sum,count_xor]; norm_num
  · intro z hz
    simp [mark,hp z hz]
  · intro i a
    have h := congrArg (fun n : ℕ => (n:ℝ)/4) (count_one i a)
    norm_num [sum_div,ite_div] at h
    exact h
  · intro i j hij a b
    have h := congrArg (fun n : ℕ => (n:ℝ)/4) (count_two i j hij a b)
    simpa [sum_div,ite_div] using h

lemma support_xor3 : SupportsPairwiseUniform xor3 := support xor3 (fun _ h => h)
lemma support_sat3 : SupportsPairwiseUniform sat3 := support sat3 (by decide +kernel)

/-- Exponential lower bound for every fixed approximation factor below 2. -/
theorem xor3_lower (gap : BCK) {α : ℝ}
    (ha : 1 ≤ α) (ha' : α < 2) : FactorLower xor3 α := by
  apply factor_lower factorization gap support_xor3 ha
  rw [density_xor3]
  linarith

/-- Exponential lower bound for every fixed approximation factor below 8/7. -/
theorem sat3_lower (gap : BCK) {α : ℝ}
    (ha : 1 ≤ α) (ha' : α < 8/7) : FactorLower sat3 α := by
  apply factor_lower factorization gap support_sat3 ha
  rw [density_sat3]
  linarith

end Arbitrary.Fixed
