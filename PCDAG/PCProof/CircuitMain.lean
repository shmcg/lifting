import PCProof.Lifting
import PCProof.CircuitBound

/-! # Exponential monotone circuit lower bounds for sparse binary span programs -/
namespace PCL
open SpanGame

/-- Specialize the proved lifting theorem at the density of the bounded
incidence matrices from the finite counting construction. -/
theorem span_lift_case : ∃ q : ℕ, 0 < q ∧ LiftCase (Fin q) 2 := by
  obtain ⟨q,hq,lift⟩ := lifting_reciprocal 432 (by decide)
  refine ⟨q,hq,?_⟩
  intro a ha star charge s hs D
  have hn : 2 * 432 ≤ Fintype.card (Edge a) := by rw [edges]; omega
  have h := lift (Edge a) (Vert a) ℚ (Tseitin star charge) s hn hs D
  rw [edges,Nat.mul_div_cancel_left _ (by decide : 0 < 432)] at h
  exact h

/-- One address alphabet works at all large lengths. Each function is the
span predicate for vectors of Hamming weight at most 451, with padding. -/
theorem binary_span_exponential :
    ∃ q L₀ : ℕ, 0 < q ∧ ∀ L ≥ L₀,
      let a := L / denom (Fin q)
      ∃ (star : Vert a → Finset (Edge a)) (charge : Vert a → ZMod 2)
          (ports : Port star (Fin q) ↪ Fin L),
        (∀ v, (star v).card ≤ 450) ∧ Monotone (padded star charge ports) ∧
        ∀ (s : ℕ) (C : MonoCircuit (Fin L) s),
          C.Computes (padded star charge ports) → 2^a < s := by
  obtain ⟨q,hq,hl⟩ := span_lift_case
  letI : NeZero q := ⟨hq.ne'⟩
  exact ⟨q,(2 + denom (Fin q)) * denom (Fin q), hq, hard_span hl⟩

/-- For every large L there is a monotone Boolean function requiring
strictly more than 2^(L/c) internal fan-in-two AND/OR gates. -/
theorem monotone_exponential :
    ∃ c L₀ : ℕ, 0 < c ∧ ∀ L ≥ L₀,
      ∃ f : (Fin L → Prop) → Prop, Monotone f ∧
        ∀ (s : ℕ) (C : MonoCircuit (Fin L) s), C.Computes f → 2^(L/c) < s := by
  obtain ⟨q,hq,hl⟩ := span_lift_case
  letI : NeZero q := ⟨hq.ne'⟩
  exact exponential hl

end PCL

