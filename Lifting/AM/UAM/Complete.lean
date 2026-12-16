/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Success
public import Lifting.AM.UAM.Tree
public import Lifting.AM.UAM.Kernel

/-!
# Search completeness under a reliable split

The probability of the union of all unsafe proposals is at most the
number of rounds times the largest one-round error. No independence
between rounds is assumed.
-/

@[expose] public section

noncomputable section
namespace UAM
open Finset
open scoped Classical

private lemma run_failure {M : Type} [Fintype M]
    (K : List M → M → ℝ) (p : List M → M → Prop)
    (hK : ∀ h i, 0 ≤ K h i) (hs : ∀ h, ∑ i, K h i = 1)
    (ε : ℝ) (he : 0 ≤ ε)
    (hp : ∀ h, (∑ i, if p h i then 0 else K h i) ≤ ε)
    (h : List M) (r : ℕ) :
    (∑ z : Fin r → M, if Along p h z then 0 else run K h r z) ≤ r * ε := by
  induction r generalizing h with
  | zero => simp [Along]
  | succ r ih =>
    rw [sum_transcript_succ]
    calc
      _ ≤ ∑ i, ((if p h i then 0 else K h i) + K h i * (r * ε)) := by
        apply sum_le_sum
        intro i _
        simp only [run_cons, Along, Fin.cons_zero, Fin.cons_succ]
        by_cases hi : p h i
        · simp only [hi, true_and, ite_true, zero_add]
          have heq (z : Fin r → M) :
              (if Along p (i::h) z then 0 else K h i * run K (i::h) r z) =
                K h i * (if Along p (i::h) z then 0 else run K (i::h) r z) := by
            split <;> simp
          simp_rw [heq, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (ih (i :: h)) (hK h i)
        · simp only [hi, false_and, ite_false, ← Finset.mul_sum, run_sum K hs, mul_one]
          exact le_add_of_nonneg_right (mul_nonneg (hK h i)
            (mul_nonneg (Nat.cast_nonneg r) he))
      _ ≤ _ := by
        rw [sum_add_distrib, ← Finset.sum_mul, hs, one_mul, Nat.cast_succ]
        linarith only [hp h]

private lemma all_rounds_error (c : ℕ) :
    (rounds c : ℝ) * (2 * (2:ℝ)^c * Real.exp (-20 * ((c:ℝ)+1))) ≤ 1/100 := by
  have hc : (c:ℝ) + 1 ≤ 2^c := by
    exact_mod_cast Nat.lt_two_pow_self (n := c)
  have hexp : (2:ℝ)^(c+c+12) ≤ Real.exp (20 * ((c:ℝ)+1)) := by
    have ht : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc
      _ ≤ (Real.exp 1)^(c+c+12) := pow_le_pow_left₀ (by norm_num) ht _
      _ = Real.exp (((c+c+12 : ℕ):ℝ) * 1) := (Real.exp_natCast_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) c]
  rw [neg_mul, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  unfold rounds
  push_cast
  rw [pow_add,pow_add] at hexp
  have hmul := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (2:ℝ)^c)
  linarith only [hexp, hmul, show 0 ≤ (2:ℝ)^c * 2^c from by positivity]

theorem complete {n c : ℕ} (C : Cover n c) (D x y : W n) (w : Lab c)
    (hg : good C D x y) (haw : C.A x w = true) (hbw : C.B y w = true) :
    99/100 ≤ ∑ z : Trace c, if passed (C.A x) (C.B y) z then
        run (jointK (score C) (C.A x) (C.B y) D) [] (rounds c) z else 0 := by
  let K := jointK (score C) (C.A x) (C.B y) D
  let p := safeAt C D x y w
  have hn : ∀ h i, 0 ≤ K h i := jointK_nonneg _ _ _ _
  have hs : ∀ h, ∑ i, K h i = 1 := jointK_sum _ _ _ _
  have hbad : ∀ h, (∑ i, if p h i then 0 else K h i) ≤
      2 * (2:ℝ)^c * Real.exp (-20 * ((c:ℝ)+1)) := by
    intro h
    simpa only [p, K, safeAt] using
      jointK_bad (score C) (C.A x) (C.B y) (score_bound C) D h w haw hbw
  have hfail := (run_failure K p hn hs _ (by positivity) hbad [] (rounds c)).trans
    (all_rounds_error c)
  have hmass : (1:ℝ) ≤ (∑ z : Trace c, if passed (C.A x) (C.B y) z then
      run K [] (rounds c) z else 0) +
        (∑ z : Trace c, if Along p [] z then 0 else run K [] (rounds c) z) := by
    rw [← run_sum K hs [] (rounds c), ← sum_add_distrib]
    apply sum_le_sum
    intro z _
    by_cases h : Along p [] z
    · rw [ite_eq_left h, ite_eq_left (passed_of_safe hg haw hbw h), add_zero]
    · rw [ite_eq_right h]
      exact le_add_of_nonneg_left (by split; exact run_nonneg _ hn _ _ _; exact le_rfl)
  change (99:ℝ)/100 ≤ ∑ z : Trace c, if passed (C.A x) (C.B y) z then
        run K [] (rounds c) z else 0
  linarith only [hmass,hfail]

end UAM
