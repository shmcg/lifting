import PCProof.AllDegrees
import PCProof.Lifting

/-! # The all-degree theorem in the original Index DAG API -/

namespace PCAll
open PCL

/-- Fix the alphabet before choosing the relation, length, field or DAG. -/
theorem lifting :
    ∃ k : ℕ, 0 < k ∧ ∀ (I Z K : Type) [Fintype I] [DecidableEq I] [Field K]
      (R : (I → Bool) → Z → Prop) (s : ℕ),
      IndexDAG I Z (Fin k) R s →
      PolynomialCalculus K R (256 * Nat.clog 2 (2*s)) 1 := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, m = 32768 := ⟨_,rfl⟩
  have h : 0 < m := by omega
  refine ⟨2*m*2^m, by positivity, ?_⟩
  intro I Z K _ _ _ R s P
  exact all_degrees hm K P

/-- In particular, degree greater than 256(d+1) forces size greater than
2^d. No condition on the number of coordinates is needed. -/
theorem rectangle_lower :
    ∃ k : ℕ, 0 < k ∧ ∀ (I Z K : Type) [Fintype I] [DecidableEq I] [Field K]
      (R : (I → Bool) → Z → Prop) (d : ℕ),
      (¬ PolynomialCalculus K R (256 * (d+1)) 1) →
      ∀ s, IndexDAG I Z (Fin k) R s → 2^d < s := by
  obtain ⟨k,hk,h⟩ := PCAll.lifting
  refine ⟨k,hk,?_⟩
  intro I Z K _ _ _ R d lower s P
  apply lt_of_not_ge
  intro hs
  apply lower
  apply (h I Z K R s P).weaken
  apply Nat.mul_le_mul_left
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ hs

end PCAll
