/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.Bounded.Uniform

/-! # Private randomness and unique proofs on disjoint inputs -/

public section

namespace Cslib.Communication.Hierarchy.AM

open scoped Classical

/-- Each player uses an independent uniform private tape. The two tapes
together index a family of rectangles. Only disjoint inputs need have
at most one accepting label for every fixed pair of tapes. -/
theorem disj_private_unambiguous {R Q : Type}
    [Fintype R] [Nonempty R] [Fintype Q] [Nonempty Q] {n c : ℕ}
    (A : Word n → R → Fin (2^c) → Prop) (B : Word n → Q → Fin (2^c) → Prop)
    (hu : ∀ x y, disj n x y → ∀ r q i j,
      A x r i → B y q i → A x r j → B y q j → i = j)
    (hc : ∀ x y, disj n x y → 1 ≤ prob (fun p : R × Q => ∃ i, A x p.1 i ∧ B y p.2 i))
    (hs : ∀ x y, ¬disj n x y → prob (fun p : R × Q => ∃ i, A x p.1 i ∧ B y p.2 i) ≤ 1/2) :
    n ≤ 10^35 * (c+1)^4 := by
  have hd {x y : Word n} (h : UAM.apart x y) : disj n x y := by
    intro i hi
    exact Bool.false_ne_true ((h i hi.1).symm.trans hi.2)
  let C : R × Q → UAM.Bounded.Family n c 1 := fun p => {
    A := fun x i => decide (A x p.1 i)
    B := fun y i => decide (B y p.2 i)
    bound := by
      intro x y h
      apply Finset.card_le_one.mpr
      intro i hi j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi hj
      exact hu x y (hd h) p.1 p.2 i j hi.1 hi.2 hj.1 hj.2
  }
  have hp (x y : Word n) :
      (∑ p, (1:ℝ) / Fintype.card (R × Q) * UAM.Bounded.hit (C p) x y) =
        prob (fun p : R × Q => ∃ i, A x p.1 i ∧ B y p.2 i) := by
    have hprob (E : R × Q → Prop) :
        prob E = ∑ p, if E p then (1:ℝ) / Fintype.card (R × Q) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div, prob]
    rw [hprob]
    apply Finset.sum_congr rfl
    intro p _
    simp [UAM.Bounded.hit, UAM.Bounded.Found, C, mul_ite]
  refine (UAM.Bounded.perfect_lower_bound le_rfl C
    (fun _ => (1:ℝ) / Fintype.card (R × Q)) (fun _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self (by positivity)])
    ?_ ?_).trans ?_
  · intro x y h
    exact (hc x y (hd h)).trans (hp x y).ge
  · intro x y h
    obtain ⟨i, hi, _⟩ := h
    exact (hp x y).le.trans (hs x y (fun hxy => hxy i hi))
  · simp

end Cslib.Communication.Hierarchy.AM
