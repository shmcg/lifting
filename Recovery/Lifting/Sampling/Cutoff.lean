import Lifting.Sampling.Log

/-!
# Choosing the recovery degree

Use the same upper bound on the logarithmic loss before the exponential
degree factor both to select the degree and to bound the support cost.
-/
noncomputable section
namespace Arbitrary.Sampling
open Arbitrary.Sparse

private lemma degree_interval {K α t : ℝ} (hK : 0 < K) (hα : 0 < α) (ht : 1 ≤ t) :
    ∃ d : ℕ, K * t ≤ α * d ∧ (d : ℝ) ≤ (K / α + 1) * t := by
  have ht' := zero_le_one.trans ht
  let d := ⌈K / α * t⌉₊
  refine ⟨d, ?_, ?_⟩
  · calc
      K * t = α * (K / α * t) := by
        rw [← mul_assoc, mul_div_cancel₀ K hα.ne']
      _ ≤ α * d := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hα.le
  · apply (Nat.ceil_lt_add_one (show 0 ≤ K / α * t by positivity)).le.trans
    rw [add_mul, one_mul]
    exact add_le_add le_rfl ht

private lemma cutoff_loss {M η : ℝ} (hm : 1 ≤ M) (hη : 0 < η) (hη' : η ≤ 1) (q : ℕ) :
    lg M + lg (4/η * (4/η * (2 * 2^q))) - lg (η/8) ≤
      (lg M + 8) * ((q : ℝ) + lg (2/η)) := by
  have h4 : lg 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, lg_pow (by norm_num), lg_two]
    norm_num
  have h8 : lg 8 = 3 := by
    rw [show (8:ℝ) = 2^3 by norm_num, lg_pow (by norm_num), lg_two]
    norm_num
  have h2 : lg (2/η) = 1 - lg η := by rw [lg_div (by norm_num) hη, lg_two]
  have hs := lg_slack hη hη'
  have ht : 1 ≤ (q : ℝ) + lg (2/η) := hs.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hw := mul_le_mul_of_nonneg_left ht (lg_nonneg hm)
  rw [lg_mul (by positivity) (by positivity), lg_mul (by positivity) (by positivity),
    lg_mul (by positivity) (by positivity), lg_pow (by norm_num), lg_two,
    lg_div (by norm_num) hη, lg_div hη (by norm_num), h4, h8]
  linarith only [hs, hw, h2, Nat.cast_nonneg (α := ℝ) q]

/-- Linear cost in the qubit count plus the number of bits of error tolerance. -/
theorem recovery_cutoff {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ (q r : ℕ) (η : ℝ), 0 < η → η ≤ 1 → r ≤ 2 * 2^q →
      ∃ d : ℕ, C * Real.exp (-c*d) * ((4/η) * ((4/η) * (r:ℝ))) ≤ η/8 ∧
        (d:ℝ) + lg ((jointSize (C * 9^d * ((4/η) * ((4/η) * (r:ℝ)))) (η/8) + 1 : ℕ) : ℝ)
          ≤ A * ((q:ℝ) + lg (2/η)) := by
  let M := max 1 C
  let K := lg M + 8
  let α := c / Real.log 2
  have hm : 1 ≤ M := le_max_left _ _
  have hm' : 0 < M := hC.trans_le (le_max_right _ _)
  have hK : 0 < K := add_pos_of_nonneg_of_pos (lg_nonneg hm) (by norm_num)
  have hα : 0 < α := div_pos hc logTwoPos
  have h9 : 0 ≤ lg 9 := lg_nonneg (by norm_num)
  refine ⟨7 + 3 * K + (1 + 3 * lg 9) * (K / α + 1), by positivity, ?_⟩
  intro q r η hη hη' hr
  let t := (q:ℝ) + lg (2/η)
  let L := 4/η * (4/η * (2 * 2^q))
  have ht : 1 ≤ t := (lg_slack hη hη').trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hL : 1 ≤ L := by
    have h4 : 1 ≤ 4 / η := (le_div_iff₀ hη).mpr (by linarith only [hη'])
    have h2 : (1:ℝ) ≤ 2 := by norm_num
    exact one_le_mul_of_one_le_of_one_le h4 (one_le_mul_of_one_le_of_one_le h4
      (one_le_mul_of_one_le_of_one_le h2 (one_le_pow₀ h2)))
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hrL : 4/η * (4/η * (r:ℝ)) ≤ L :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hr : (r:ℝ) ≤ 2 * 2^q)
        (by positivity)) (by positivity)
  have hbase : lg M + lg L - lg (η/8) ≤ K * t := cutoff_loss hm hη hη' q
  obtain ⟨d, hd, hd'⟩ := degree_interval hK hα ht
  have hdom (x : ℝ) (hx : 0 < x) :
      C * x * (4/η * (4/η * (r:ℝ))) ≤ M * x * L :=
    mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hx.le) hrL
      (by positivity) (by positivity)
  refine ⟨d, ?_, ?_⟩
  · apply (hdom _ (Real.exp_pos _)).trans
    apply (lg_le_iff (by positivity) (by positivity)).mp
    rw [lg_mul (by positivity) hL', lg_mul hm' (Real.exp_pos _), lg_exp,
      show -c * (d:ℝ) / Real.log 2 = -(α * d) by unfold α; ring]
    linarith only [hbase, hd]
  · have hT : 1 ≤ M * 9^d * L := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ (by norm_num))) hL
    have hJ := lg_joint hT (hdom (9^d) (by positivity)) (by positivity : 0 < η/8)
      (by linarith only [hη'])
    rw [lg_mul (by positivity) hL', lg_mul hm' (by positivity), lg_pow (by norm_num)] at hJ
    have hprod := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 1 + 3 * lg 9)
    change (d : ℝ) + _ ≤ _ * t
    linarith only [hbase, hJ, hprod, ht]

end Arbitrary.Sampling
