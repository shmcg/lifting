module

public import Lifting.FourBit.Signed.Difference
public import Mathlib.Tactic.FieldSimp

/-! The interpolation error as one additional divided difference. -/

@[expose] public section
noncomputable section
namespace FourBit.Signed
open Finset

theorem denom_ne (T : Finset ℕ) (t : ℕ) : (∏ u ∈ T.erase t, ((t:ℝ)-u)) ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro u hu
  exact sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp hu).1.symm)

/-- The identity holds also at knots, where both sides vanish. -/
theorem lagrange (T : Finset ℕ) (P : ℕ → ℝ) (w : ℕ) :
    P w - ∑ t ∈ T, (P t / ∏ u ∈ T.erase t, ((t : ℝ) - u)) *
        ∏ u ∈ T.erase t, ((w : ℝ) - u) =
      dd (insert w T) P * ∏ u ∈ T, ((w : ℝ) - u) := by
  by_cases hw : w ∈ T
  · have hz : (∏ u ∈ T, ((w : ℝ) - u)) = 0 := prod_eq_zero hw (sub_self _)
    rw [hz, mul_zero, sum_eq_single_of_mem w hw]
    · rw [div_mul_cancel₀ _ (denom_ne T w), sub_self]
    · intro t ht htw
      rw [prod_eq_zero (mem_erase.mpr ⟨htw.symm, hw⟩)
        (f := fun u : ℕ => ((w : ℝ) - u)) (sub_self _), mul_zero]
  · have hw' : (∏ u ∈ T, ((w : ℝ) - u)) ≠ 0 := by
      simpa only [erase_eq_of_notMem hw] using denom_ne T w
    unfold dd
    rw [sum_insert hw, erase_insert hw, add_mul, div_mul_cancel₀ _ hw', sum_mul, sub_eq_add_neg,
      ← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro t ht
    have htw : t ≠ w := by rintro rfl; contradiction
    have htw' : (t : ℝ) - w ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast htw)
    have hwt : (w : ℝ) - t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast htw.symm)
    have hd := denom_ne T t
    rw [erase_insert_of_ne htw.symm, prod_insert (by simpa [htw.symm] using hw : w ∉ T.erase t)]
    rw [← mul_prod_erase T (fun u : ℕ => (w : ℝ) - u) ht]
    field_simp
    ring

end FourBit.Signed
