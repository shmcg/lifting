import Lifting.Arbitrary.Noise
import Lifting.Balanced.PositiveCut

/-! Bias tests for conical juntas. Local nonnegative terms admit a Bernstein
basis expansion with nonnegative coefficients. Three interior biases or two
biases at an endpoint suffice to detect large width. -/
noncomputable section
namespace Arbitrary.Uniform
open Finset
open scoped BigOperators
open Balanced (Word)
open Balanced.Positive (Conical)
variable {n d : ℕ} {s : Finset (Fin n)} {f : Word n → ℝ}

private def wt (b : Bool) (t : ℝ) (a : Bool) : ℝ :=
  if a = b then 2*(1-t) else 2*t

private def pin (s : Finset (Fin n)) (i : Fin n) (x y : Bool) : ℝ :=
  if i ∈ s then if x = y then 2 else 0 else 1

private lemma local_bias (b : Bool) (t : ℝ)
    (hm : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y) :
    noiseAt b t f = 𝔼 z, f z * ∏ i ∈ s, wt b t (z i) := by
  have hexp (x : Word n) : f x = 𝔼 z : Word n, f z * ∏ i, pin s i (x i) (z i) := by
    have hs (i : Fin n) : (𝔼 y, pin s i (x i) y) = 1 := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
      by_cases hi : i ∈ s <;> cases h : x i <;> norm_num [pin, h, hi]
    have hone : (𝔼 z : Word n, ∏ i, pin s i (x i) (z i)) = 1 := by
      rw [Balanced.Signed.tensorMean (fun i y => pin s i (x i) y)]
      exact prod_eq_one fun i _ => hs i
    calc
      _ = 𝔼 z : Word n, f x * ∏ i, pin s i (x i) (z i) := by rw [← mul_expect, hone, mul_one]
      _ = _ := by
        refine expect_congr rfl fun z _ => ?_
        by_cases h : ∀ i ∈ s, x i = z i
        · rw [hm x z h]
        · push Not at h
          obtain ⟨i,hi,hn⟩ := h
          have hzero : (∏ j, pin s j (x j) (z j)) = 0 :=
            prod_eq_zero (mem_univ i) (by simp [pin, hi, hn])
          simp [hzero]
  change (𝔼 x, f x * ∏ i, wt b t (x i)) = _
  conv_lhs => rw [funext hexp]
  simp only [expect_mul]
  rw [expect_comm]
  refine expect_congr rfl fun z _ => ?_
  simp only [mul_assoc, ← prod_mul_distrib, ← mul_expect]
  rw [Balanced.Signed.tensorMean (fun i a => pin s i a (z i) * wt b t a)]
  congr 1
  have hrow (i : Fin n) : (𝔼 a, pin s i a (z i) * wt b t a) =
      if i ∈ s then wt b t (z i) else 1 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
    by_cases hi : i ∈ s <;> cases b <;> cases he : z i <;> norm_num [pin, wt, he, hi] <;> ring
  simp_rw [hrow]
  rw [← prod_filter]
  simp

private lemma wt_nn (b : Bool) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (a : Bool) :
    0 ≤ wt b t a := by unfold wt; split <;> linarith

theorem endpoint_conical (b : Bool) {h : ℝ} (hh : 0 < h) (hu : h ≤ 1)
    (hd : (d:ℝ)*h ≤ 1/32) (hf : Conical d f) :
    31/32 * noiseAt b 0 f ≤ noiseAt b h f := by
  induction hf with
  | add _ _ ih ig =>
    simp only [noiseAt,add_mul,expect_add_distrib] at *
    rw [mul_add]
    exact add_le_add ih ig
  | localTerm s hs f hn hm =>
    rw [local_bias b 0 hm,local_bias b h hm,mul_expect]
    refine expect_le_expect fun z _ => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hn _)
    have hp : 31/32 ≤ (1-h)^s.card := by
      have ht := one_add_mul_le_pow (a := -h) (by linarith) s.card
      rw [← sub_eq_add_neg] at ht
      have hs' : (s.card:ℝ) ≤ d := by exact_mod_cast hs
      nlinarith
    refine (mul_le_mul_of_nonneg_right hp
      (prod_nonneg fun i _ => wt_nn b le_rfl zero_le_one (z i))).trans ?_
    rw [← prod_const, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => mul_nonneg (sub_nonneg.mpr hu)
        (wt_nn b le_rfl zero_le_one (z i))) fun i _ => ?_
    unfold wt
    split <;> linarith

private lemma three_weights (b : Bool) {h : ℝ} (hh : 0 < h) (hu : h ≤ 1/16)
    (hd : (d:ℝ)*h^2 ≤ 1/256) (hs : s.card ≤ d) (z : Word n) :
    (∏ i ∈ s, wt b (1/2+h) (z i)) ≤
      (∏ i ∈ s, wt b (1/2-h) (z i)) + (∏ i ∈ s, wt b (1/2+3*h) (z i)) / 3 := by
  let B (t : ℝ) := ∏ i ∈ s, wt b t (z i)
  let u := 1/2-h
  let v := 1/2+h
  let w := 1/2+3*h
  have h2 : h^2 ≤ 1/256 := by nlinarith
  have hm : 0 ≤ 1 - 64*h^2 := by linarith
  have hp : 3/4 ≤ (1-64*h^2)^s.card := by
    have ht := one_add_mul_le_pow (a := -(64*h^2)) (by linarith) s.card
    rw [← sub_eq_add_neg] at ht
    have hs' : (s.card:ℝ) ≤ d := by exact_mod_cast hs
    nlinarith [mul_le_mul_of_nonneg_right hs' (sq_nonneg h)]
  have hprod : 3/4 * B v ^ 2 ≤ B u * B w := by
    refine (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans ?_
    unfold B
    rw [← prod_const, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => mul_nonneg hm (sq_nonneg _)) fun i _ => ?_
    have he : wt b u (z i) * wt b w (z i) = wt b v (z i) ^ 2 - 16*h^2 := by
      unfold wt u v w
      split <;> ring
    have hb : 1/2 ≤ wt b v (z i) := by unfold wt v; split <;> linarith
    rw [he]
    have hz : 1/4 ≤ wt b v (z i) ^ 2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg h)]
  have hn : 0 ≤ B u := prod_nonneg fun _ _ => wt_nn b (by unfold u; linarith) (by unfold u; linarith) _
  have hn' : 0 ≤ B w := prod_nonneg fun _ _ => wt_nn b (by unfold w; linarith) (by unfold w; linarith) _
  change B v ≤ B u + B w / 3
  nlinarith [sq_nonneg (3*B u - B w)]

theorem interior_conical (b : Bool) {h : ℝ} (hh : 0 < h) (hu : h ≤ 1/16)
    (hd : (d:ℝ)*h^2 ≤ 1/256) (hf : Conical d f) :
    noiseAt b (1/2+h) f ≤ noiseAt b (1/2-h) f + noiseAt b (1/2+3*h) f / 3 := by
  induction hf with
  | add _ _ ih ig =>
    simp only [noiseAt,add_mul,expect_add_distrib] at *
    linarith
  | localTerm s hs f hn hm =>
    rw [local_bias b _ hm,local_bias b _ hm,local_bias b _ hm, expect_div, ← expect_add_distrib]
    refine expect_le_expect fun z _ => ?_
    rw [mul_div_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (three_weights b hh hu hd hs z) (hn z)
end Arbitrary.Uniform
