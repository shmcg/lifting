import PCProof.TseitinSigns

/-! Walsh characters of the Boolean cube indexed by finite sets of variables. -/
namespace PCL.TS
open Finset
open scoped symmDiff

variable {I : Type}

def chi (A : Finset I) (z : I → Bool) : ℚ :=
  sign (∑ i ∈ A, if z i then (1 : ZMod 2) else 0)

@[simp] lemma chi_empty (z : I → Bool) : chi ∅ z = 1 := by simp [chi, sign]

lemma chi_singleton (i : I) (z : I → Bool) : chi {i} z = if z i then -1 else 1 := by
  cases h : z i <;> simp [chi, sign, h]

lemma sign_add (u v : ZMod 2) : sign (u+v) = sign u * sign v := by
  by_cases hv : v = 0
  · simp [hv, sign]
  · rw [sign_shift u v hv]
    simp [sign, hv]

lemma chi_delta [Fintype I] [DecidableEq I] (A B : Finset I) (z : I → Bool) :
    chi (A ∆ B) z = chi A z * chi B z := by
  rw [chi, sum_delta, sign_add]
  rfl

end PCL.TS
