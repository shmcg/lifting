module

public import Lifting.FourBit.Signed.SignedRank

/-!
# Two measures for sign-rank lower bounds

The first measure is nonnegative and supported on the promise. The second may
be signed, has mass one, and is pointwise dominated by the first. Controlling
the nonconstant Fourier coefficients of the second measure suffices because
the recovered second moment is nonnegative and has a known average.
-/

@[expose] public section

noncomputable section

namespace FourBit.Signed

open Finset SOSLift.Gadget
open scoped BigOperators

variable {n : ℕ}

/-- Uniform Fourier coefficient of a function on the logical cube. -/
def fourier (f : Mask n → ℝ) (s : Mask n) := 𝔼 z, f z * character s z

/-- Fourier mass with gain `γ` in each active coordinate. At `√2` this is `mass`. -/
def weightedMass (γ : ℝ) (P : Mask n → ℝ) : ℝ :=
  ∑ s, γ ^ weight s * |fourier P s|

private lemma delta (z y : Mask n) :
    ∑ s, character s z * character s y =
      if z = y then (Fintype.card (Mask n) : ℝ) else 0 := by
  let f := fun (i : Fin n) (b : Bool) =>
    (if b then (if z i then (1 : ℝ) else -1) else 1) *
    (if b then (if y i then (1 : ℝ) else -1) else 1)
  have hf (i : Fin n) : ∑ b, f i b = if z i = y i then 2 else 0 := by
    rw [Fintype.sum_bool]
    unfold f
    cases z i <;> cases y i <;> norm_num
  simp only [character, ← prod_mul_distrib]
  change (∑ s : Mask n, ∏ i, f i (s i)) = _
  rw [← Fintype.prod_sum f]
  simp_rw [hf]
  split
  · next h => subst y; simp [Mask]
  · next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    exact ite_eq_right hi

theorem inversion (f : Mask n → ℝ) (z : Mask n) :
    ∑ s, fourier f s * character s z = f z := by
  simp only [fourier, expect_mul, ← expect_sum_comm, mul_assoc, ← mul_sum, delta]
  rw [Fintype.expect_eq_sum_div_card]
  simp [mul_ite]

private theorem pair_expansion (a P : Mask n → ℝ) :
    ∑ z, a z * P z = ∑ s, fourier P s * ∑ z, a z * character s z := by
  simp only [mul_sum]
  rw [sum_comm (f := fun s z => fourier P s * (a z * character s z))]
  simp only [mul_left_comm (fourier P _) (a _), ← mul_sum, inversion]

private theorem pair_upper {γ α : ℝ} (a P : Mask n → ℝ)
    (h : ∀ s, |∑ z, a z * character s z| ≤ α * γ ^ weight s) :
    ∑ z, a z * P z ≤ α * weightedMass γ P := by
  rw [pair_expansion, weightedMass, mul_sum]
  apply sum_le_sum
  intro s _
  refine (le_abs_self _).trans ?_
  rw [abs_mul, ← mul_assoc α, mul_comm |fourier P s|]
  exact mul_le_mul_of_nonneg_right (h s) (abs_nonneg _)

private theorem pair_lower {γ β : ℝ} (b Q : Mask n → ℝ)
    (hb : ∑ z, b z = 1) (hβ : 0 ≤ β)
    (h : ∀ s : Mask n, s ≠ (fun _ => false) →
      |∑ z, b z * character s z| ≤ β * γ ^ weight s) :
    (1 + β) * (𝔼 z, Q z) - β * weightedMass γ Q ≤ ∑ z, b z * Q z := by
  let t : Mask n := fun _ => false
  have hc (z) : character t z = 1 := by simp [character, t]
  have hw : weight t = 0 := by simp [weight, t]
  have hz : (1 + β) * (𝔼 z, Q z) =
      ∑ s : Mask n, if s = t then (1 + β) * fourier Q t else 0 := by
    simp [fourier, hc]
  rw [pair_expansion, hz, weightedMass, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro s _
  by_cases hs : s = t
  · subst s
    simp only [ite_eq_left, hw, pow_zero, one_mul, hc, mul_one, hb]
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self (fourier Q t)) hβ]
  rw [ite_eq_right hs, zero_sub]
  refine neg_le.mpr ?_
  refine (neg_le_abs _).trans ?_
  rw [abs_mul, ← mul_assoc β, mul_comm |fourier Q s|]
  exact mul_le_mul_of_nonneg_right (h s hs) (abs_nonneg _)

/-- A pair of Fourier tests bounds the dimension of any realization yielding
the indicated moments. The gain may be chosen independently of the gadget. -/
theorem twoTestBound {γ α β r : ℝ} (hr : 0 ≤ r)
    (f μ b P Q : Mask n → ℝ)
    (hμ : ∀ z, 0 ≤ μ z) (hsupp : ∀ z, f z = 0 → μ z = 0)
    (hdom : ∀ z, b z ≤ μ z) (hb : ∑ z, b z = 1)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h₁ : ∀ s, |∑ z, μ z * f z * character s z| ≤ α * γ ^ weight s)
    (h₂ : ∀ s : Mask n, s ≠ (fun _ => false) →
      |∑ z, b z * character s z| ≤ β * γ ^ weight s)
    (hP : weightedMass γ P ≤ 1) (hQ : weightedMass γ Q ≤ 1)
    (hm : 1 ≤ r * 𝔼 z, Q z) (hn : ∀ z, 0 ≤ Q z)
    (hpair : ∀ z, f z ≠ 0 → Q z ≤ f z * P z) :
    1 + β ≤ r * (α + β) := by
  have hcmp : ∑ z, b z * Q z ≤ ∑ z, μ z * f z * P z := by
    refine sum_le_sum fun z _ => ?_
    refine (mul_le_mul_of_nonneg_right (hdom z) (hn z)).trans ?_
    by_cases hf : f z = 0
    · simp [hsupp z hf]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpair z hf) (hμ z)
  have hleft := pair_lower b Q hb hβ h₂
  have hright := pair_upper (fun z => μ z * f z) P h₁
  have hmean : (1 + β) * (𝔼 z, Q z) ≤ α + β := by
    linarith only [hleft.trans (hcmp.trans hright),
      mul_le_mul_of_nonneg_left hP hα, mul_le_mul_of_nonneg_left hQ hβ]
  calc
    1 + β = (1 + β) * 1 := (mul_one _).symm
    _ ≤ (1 + β) * (r * 𝔼 z, Q z) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = r * ((1 + β) * 𝔼 z, Q z) := mul_left_comm _ _ _
    _ ≤ r * (α + β) := mul_le_mul_of_nonneg_left hmean hr

/-- Two measures certify the sign-rank lower bound for the four-bit lift.
Zeroes of `f` are outside the promise. The conclusion is cross-multiplied. -/
theorem twoTestRank (f : Mask n → ℝ) (hf : ∀ z, f z ≠ 0 → f z = 1 ∨ f z = -1)
    (M : Matrix (Word n) (Word n) ℝ)
    (h : ∀ x y, f (word x y) ≠ 0 → 0 < f (word x y) * M x y)
    (μ b : Mask n → ℝ) (hμ : ∀ z, 0 ≤ μ z) (hsupp : ∀ z, f z = 0 → μ z = 0)
    (hdom : ∀ z, b z ≤ μ z) (hb : ∑ z, b z = 1)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h₁ : ∀ s, |∑ z, μ z * f z * character s z| ≤ α * (√2) ^ weight s)
    (h₂ : ∀ s : Mask n, s ≠ (fun _ => false) →
      |∑ z, b z * character s z| ≤ β * (√2) ^ weight s) :
    1 + β ≤ (M.rank : ℝ) * (α + β) := by
  have hne : ∃ z, f z ≠ 0 := by
    by_contra! he
    have hle := sum_le_sum (s := univ) fun z _ => (hdom z).trans_eq (hsupp z (he z))
    norm_num [hb] at hle
  obtain ⟨P, Q, hP, hQ, hm, hn, hpair⟩ := matrixPair f hf hne M h
  exact twoTestBound (by positivity) f μ b P Q hμ hsupp hdom hb hα hβ h₁ h₂ hP hQ hm hn hpair

end FourBit.Signed
