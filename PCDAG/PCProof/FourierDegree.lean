import PCProof.PolySyntax
import PCProof.Chi

/-!
# Polynomial degree bounds Walsh degree

Multiplication by a Boolean coordinate sends each Walsh character to a
linear combination of two characters. A monomial of arbitrary powers behaves
on the cube like the squarefree monomial on its support.
-/
namespace PCL.TS

open MvPolynomial Finset
open scoped symmDiff

variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}

lemma bit_mul_span (i : I) {f : (I → Bool) → ℚ}
    (hf : f ∈ Submodule.span ℚ (chi '' {A : Finset I | A.card ≤ d})) :
    (fun z => (if z i then (1 : ℚ) else 0) * f z) ∈
    Submodule.span ℚ (chi '' {A : Finset I | A.card ≤ d + 1}) := by
  let U := Submodule.span ℚ (chi '' {A : Finset I | A.card ≤ d + 1})
  refine Submodule.span_induction
    (p := fun g _ => (fun z => (if z i then (1 : ℚ) else 0) * g z) ∈ U) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨A,hA,rfl⟩
    change A.card ≤ d at hA
    have h1 : chi A ∈ U :=
      Submodule.subset_span ⟨A,hA.trans (Nat.le_succ _),rfl⟩
    have hc : (A ∆ {i}).card ≤ d + 1 := by
      apply (card_le_card symmDiff_subset_union).trans
      exact (card_union_le A {i}).trans (by simpa using hA)
    have h2 : chi (A ∆ {i}) ∈ U := Submodule.subset_span ⟨_,hc,rfl⟩
    have he :
        (fun z => (if z i then (1 : ℚ) else 0) * chi A z) =
        (1 / 2 : ℚ) • (chi A - chi (A ∆ {i})) := by
      funext z
      rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, chi_delta, chi_singleton]
      cases h : z i <;> simp
      ring
    rw [he]
    exact U.smul_mem _ (U.sub_mem h1 h2)
  · simp only [Pi.zero_apply, mul_zero]
    exact U.zero_mem
  · intro x y _ _ hx hy
    simpa only [Pi.add_apply, mul_add, ← Pi.add_def] using U.add_mem hx hy
  · intro a x _ hx
    convert U.smul_mem a hx using 1
    funext z
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

lemma bit_prod_span (S : Finset I) (hS : S.card ≤ d) :
    (fun z : I → Bool => ∏ i ∈ S, if z i then (1 : ℚ) else 0) ∈
    Submodule.span ℚ (chi '' {A : Finset I | A.card ≤ d}) := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    apply Submodule.subset_span
    refine ⟨∅,Nat.zero_le _,?_⟩
    funext z
    simp
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at hS
    cases d with
    | zero => omega
    | succ d =>
      simpa only [prod_insert hi] using bit_mul_span i (ih (d := d) (by omega))

theorem eval_span {p : MvPolynomial I ℚ} (h : p.totalDegree ≤ d) :
    (fun z : I → Bool => MvPolynomial.eval (fun i => if z i then (1:ℚ) else 0) p) ∈
      Submodule.span ℚ (chi '' {A : Finset I | A.card ≤ d}) := by
  have he : (fun z : I → Bool => eval (fun i => if z i then (1:ℚ) else 0) p) =
      ∑ m ∈ p.support, (MvPolynomial.coeff m p) •
        (fun z : I → Bool => ∏ i ∈ m.support, if z i then (1:ℚ) else 0) := by
    funext z
    conv_lhs => rw [p.as_sum, map_sum]
    rw [Finset.sum_apply]
    apply sum_congr rfl
    intro m _
    rw [eval_monomial, Pi.smul_apply, smul_eq_mul]
    congr 1
    apply prod_congr rfl
    intro i hi
    have hne := Finsupp.mem_support_iff.mp hi
    cases hz : z i <;> simp [hne,hz]
  rw [he]
  apply Submodule.sum_mem
  intro m hm
  apply Submodule.smul_mem
  apply bit_prod_span
  apply le_trans _ ((le_totalDegree hm).trans h)
  calc
    m.support.card = ∑ _ ∈ m.support, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ m.support, m i := by
      apply sum_le_sum
      exact fun _ hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)

end PCL.TS
