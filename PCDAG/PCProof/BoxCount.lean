import PCProof.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

namespace PCL

abbrev Box (U : Type) [Fintype U] [DecidableEq U] (r : ℕ) :=
  Σ P : {P : Finset U // P.card ≤ r}, (↥P.val → Bool)

/-- A weight of k⁻¹ per pin converts the number of boxes to a product. -/
private theorem weighted_box_count (U : Type) [Fintype U] [DecidableEq U] {k : ℕ}
    (hk : 0 < k) (r : ℕ) :
    (Fintype.card (Box U r) : ℝ) ≤ (k : ℝ)^r * (2 / (k : ℝ) + 1)^Fintype.card U := by
  let f := fun (P : Finset U) => (2 / (k : ℝ))^P.card
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hw : (∑ P : Finset U, f P) = (2 / (k : ℝ) + 1)^Fintype.card U := by
    simpa [f] using Fintype.sum_pow_mul_eq_add_pow U (2 / (k : ℝ)) 1
  unfold Box
  rw [Fintype.card_sigma, Nat.cast_sum, ← hw, ← Fintype.sum_subtype_add_sum_subtype
    (fun P : Finset U => P.card ≤ r) f, mul_add]
  refine le_add_of_le_of_nonneg ?_ ?_
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro P _
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, Nat.cast_pow,
      Nat.cast_ofNat]
    calc
      (2 : ℝ)^P.val.card = (k : ℝ)^P.val.card * f P.val := by
        dsimp [f]
        rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
      _ ≤ (k : ℝ)^r * f P.val := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hk' P.property) (by dsimp [f]; positivity)
  · apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun _ _ => by dsimp [f]; positivity

private theorem one_block_bound {k : ℕ} (hk : 0 < k) :
    (2 / (k : ℝ) + 1)^k ≤ 16 := by
  have hhalf : Real.exp (1/2) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at h
    linarith
  calc
    _ ≤ Real.exp (2 / k)^k := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) k
    _ = Real.exp 2 := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity)]
    _ = Real.exp (1/2)^4 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (2:ℝ)^4 := pow_le_pow_left₀ (Real.exp_pos _).le hhalf 4
    _ = 16 := by norm_num

theorem box_count {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} (hk : 0 < k) (r : ℕ) :
    Fintype.card (Box (I × Fin k) r) ≤ k^r * 16^(Fintype.card I) := by
  have h := weighted_box_count (I × Fin k) hk r
  rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm (Fintype.card I), pow_mul] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (one_block_bound hk) (Fintype.card I))
    (by positivity))
  exact_mod_cast h'

end PCL
