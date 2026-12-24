module
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous degree estimates for the collision hierarchy

A single deterministic sample approximates every member of a finite family of
bounded tests. The sample size is linear in the logarithm of the family size.
-/

public section

open Finset
open scoped BigOperators

namespace Collision

/-- Number of draws per bit of the test index, including the sign. -/
@[expose] def sampleFactor (k : ℕ) : ℕ := 1024 * k ^ 2

variable {U Q : Type} [Fintype U] [Nonempty U] [Fintype Q]

private theorem exp_step (g : U → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (hzero : (𝔼 x, g x) = 0) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (𝔼 x, Real.exp (t * g x)) ≤ Real.exp (t ^ 2) := by
  calc
    _ ≤ 𝔼 x, (1 + t * g x + t ^ 2) := by
      refine expect_le_expect fun x _ => ?_
      have habs : |t * g x| ≤ t := by
        rw [abs_mul, abs_of_nonneg ht]
        exact mul_le_of_le_one_right ht (hg x)
      have hsq : (t * g x) ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs (t * g x)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (habs.trans ht'))).2
      linarith
    _ = t ^ 2 + 1 := by
      rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const,
        Fintype.expect_const, ← mul_expect, hzero]
      ring
    _ ≤ _ := Real.add_one_le_exp _

private theorem exp_sample (g : U → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (hzero : (𝔼 x, g x) = 0) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ) :
    (𝔼 v : Fin n → U, Real.exp (n * (t * (𝔼 j, g (v j))))) ≤
      Real.exp (n * t ^ 2) := by
  calc
    _ = 𝔼 v : Fin n → U, ∏ j, Real.exp (t * g (v j)) := by
      refine expect_congr rfl fun v _ => ?_
      rw [mul_expect, ← Real.exp_sum, ← Fintype.card_mul_expect, Fintype.card_fin]
    _ = (𝔼 x, Real.exp (t * g x)) ^ n := by
      rw [← Fintype.prod_expect (fun (_ : Fin n) (x : U) => Real.exp (t * g x)),
        prod_const, card_univ, Fintype.card_fin]
    _ ≤ (Real.exp (t ^ 2)) ^ n := pow_le_pow_left₀
      (expect_nonneg fun x _ => (Real.exp_pos _).le) (exp_step g hg hzero ht ht') _
    _ = _ := (Real.exp_natCast_mul n _).symm

private theorem centered_sample {a n : ℕ} (ha : Fintype.card Q ≤ 2^a)
    (g : Q → U → ℝ) (hg : ∀ i x, |g i x| ≤ 1)
    (hzero : ∀ i, (𝔼 x, g i x) = 0) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hn : 0 < n) (hsize : (a : ℝ) ≤ n * t ^ 2) :
    ∃ v : Fin n → U, ∀ i, (𝔼 j, g i (v j)) ≤ 2*t := by
  let weight (v : Fin n → U) (i : Q) := Real.exp (n * (t * (𝔼 j, g i (v j))))
  have hcard : (Fintype.card Q : ℝ) ≤ Real.exp a := by
    calc
      _ ≤ (2 : ℝ)^a := by exact_mod_cast ha
      _ ≤ (Real.exp 1)^a := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp 1]) _
      _ = _ := by rw [← Real.exp_natCast_mul, mul_one]
  have hmean : (𝔼 v, ∑ i, weight v i) ≤ Real.exp (a + n * t ^ 2) := by
    rw [expect_sum_comm, Real.exp_add]
    calc
      _ ≤ ∑ _i : Q, Real.exp (n * t ^ 2) :=
        sum_le_sum fun i _ => exp_sample (g i) (hg i) (hzero i) ht.le ht' n
      _ ≤ _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  obtain ⟨v, _, hv⟩ := exists_le_of_expect_le univ_nonempty hmean
  refine ⟨v, fun i => ?_⟩
  have hsingle : weight v i ≤ ∑ q, weight v q :=
    single_le_sum (f := weight v) (fun j _ => (Real.exp_pos _).le) (mem_univ i)
  have hlog := Real.exp_le_exp.mp (hsingle.trans hv)
  have hnt : 0 < (n : ℝ) * t := by positivity
  apply le_of_mul_le_mul_left _ hnt
  linarith

/-- One sample simultaneously estimates every test, with no probability of error. -/
theorem sample {k a : ℕ} (hk : 2 ≤ k) (ha : Fintype.card Q ≤ 2^a)
    (f : Q → U → ℝ) (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1) :
    ∃ v : Fin (sampleFactor k * (a+1)) → U, ∀ i,
      |(𝔼 j, f i (v j)) - (𝔼 x, f i x)| ≤ 1/(8*(k:ℝ)) := by
  let g (q : Q × Bool) (x : U) :=
    if q.2 then f q.1 x - (𝔼 u, f q.1 u) else (𝔼 u, f q.1 u) - f q.1 x
  have hg (q : Q × Bool) (x : U) : |g q x| ≤ 1 := by
    have hl : 0 ≤ 𝔼 u, f q.1 u := expect_nonneg fun u _ => (hf _ u).1
    have hu : (𝔼 u, f q.1 u) ≤ 1 := expect_le univ_nonempty fun u _ => (hf _ u).2
    have hh := hf q.1 x
    unfold g
    split <;> rw [abs_le] <;> constructor <;> linarith
  have hzero (q : Q × Bool) : (𝔼 x, g q x) = 0 := by
    cases q with
    | mk i b =>
      cases b <;> simp only [g, Bool.false_eq_true, ↓reduceIte, expect_sub_distrib,
        Fintype.expect_const, sub_self]
  have hcard : Fintype.card (Q × Bool) ≤ 2^(a+1) := by
    rw [Fintype.card_prod, Fintype.card_bool, pow_succ]
    exact Nat.mul_le_mul_right _ ha
  have hk' : 0 < k := by omega
  let t : ℝ := 1 / (32 * (k:ℝ))
  let n := sampleFactor k * (a+1)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := by
    rw [show t = 1 / (32 * (k:ℝ)) from rfl, div_le_iff₀ (by positivity)]
    linarith [(show (2 : ℝ) ≤ k by exact_mod_cast hk)]
  have hn : 0 < n := by unfold n sampleFactor; positivity
  let : NeZero n := ⟨hn.ne'⟩
  have hsize : ((a+1 : ℕ) : ℝ) ≤ n * t^2 := by
    apply le_of_eq
    unfold n sampleFactor t
    push_cast
    field_simp
    ring
  obtain ⟨v, hv⟩ := centered_sample hcard g hg hzero ht ht' hn hsize
  have ht2 : 2*t ≤ 1/(8*(k:ℝ)) := by unfold t; field_simp; norm_num
  refine ⟨v, fun i => ?_⟩
  have hl := (hv (i,false)).trans ht2
  have hu := (hv (i,true)).trans ht2
  simp only [g, Bool.false_eq_true, ↓reduceIte, expect_sub_distrib, Fintype.expect_const]
    at hl hu
  rw [abs_le]
  exact ⟨by linarith, hu⟩

end Collision
