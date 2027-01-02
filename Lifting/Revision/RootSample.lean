import Lifting.Analytic.SlackSeparation
import Lifting.Arbitrary.Low

/-! A uniform sparsification bound for one Walsh polynomial. The sample
weights need not be rational. Both tails and all words use the same draws. -/
noncomputable section
namespace CliquePSD
open Finset Balanced Real
open OddMid (Mask)
open scoped BigOperators Classical

namespace Sampling
variable {I : Type} [Fintype I] {n m : ℕ} {B δ t : ℝ}

/-- Exponential moment of one centered observation. -/
lemma digit (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∑ i, w i * x i = 0) (hb : ∀ i, |x i| ≤ 2*B) (ht : |t| * (2*B) ≤ 1) :
    (∑ i, w i * exp (t*x i)) ≤ exp ((t*(2*B))^2) := by
  calc
    _ ≤ ∑ i, w i * (t*x i + ((t*(2*B))^2 + 1)) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
      have h : |t*x i| ≤ |t| * (2*B) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg t)
      have h₁ := (abs_le.mp (abs_exp_sub_one_sub_id_le (h.trans ht))).2
      have h₂ := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs,mul_pow |t|,sq_abs,← mul_pow] at h₂
      linarith only [h₁,h₂]
    _ = (t*(2*B))^2 + 1 := by
      simp only [mul_add (w _),sum_add_distrib,mul_left_comm (w _) t,← mul_sum,
        ← sum_mul,hx,hs,one_mul,mul_zero,zero_add]
    _ ≤ _ := add_one_le_exp _

def wt (w : I → ℝ) (a : Fin m → I) := ∏ j, w (a j)

lemma mgf (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∑ i, w i * x i = 0) (hb : ∀ i, |x i| ≤ 2*B) (ht : |t| * (2*B) ≤ 1) :
    (∑ a : Fin m → I, wt w a * exp (t * ∑ j, x (a j))) ≤
    exp (m * (t*(2*B))^2) := by
  simp only [wt,mul_sum,exp_sum,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (i : I) => w i * exp (t*x i)),
    prod_const,card_univ,Fintype.card_fin,exp_natCast_mul]
  exact pow_le_pow_left₀ (sum_nonneg fun i _ => mul_nonneg (hw i) (exp_nonneg _))
    (digit w x hw hs hx hb ht) m

/-- The loss in the union bound is at most n+1 in the exponent. -/
lemma entropy (n : ℕ) : (Fintype.card (Word n) : ℝ) * 2 ≤ exp (n+1) := by
  have he : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  simp only [Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat,← pow_succ]
  rw [show (n:ℝ)+1 = ↑(n+1)* (1:ℝ) by push_cast; ring,exp_natCast_mul]
  exact pow_le_pow_left₀ (by norm_num) he (n+1)

/-- One draw sequence controls every signed test on the cube. -/
lemma simultaneous (w : I → ℝ) (x : I → Word n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hx : ∀ z, ∑ i, w i * x i z = 0) (hb : ∀ i z, |x i z| ≤ 2*B)
    (ht : 0 < t) (ht' : t * (2*B) ≤ 1)
    (hm : n+1 + m*(t*(2*B))^2 < t * (δ*m)) :
    ∃ a : Fin m → I, ∀ z, |∑ j, x (a j) z| ≤ δ*m := by
  let S := fun (a : Fin m → I) (z : Word n) => ∑ j, x (a j) z
  let F := fun a z => exp (t*S a z) + exp (-t*S a z)
  let D := exp (m * (t*(2*B))^2)
  have hd : 0 ≤ D := exp_nonneg _
  have h (z : Word n) : (∑ a, wt w a * F a z) ≤ 2*D := by
    have p := mgf (m := m) w (fun i => x i z) hw hs (hx z) (fun i => hb i z)
      (t := t) (by rwa [abs_of_pos ht])
    have q := mgf (m := m) w (fun i => x i z) hw hs (hx z) (fun i => hb i z)
      (t := -t) (by rwa [abs_neg,abs_of_pos ht])
    rw [neg_mul,neg_sq] at q
    simp only [F,mul_add,sum_add_distrib,two_mul]
    exact add_le_add p q
  have hw' : (∑ a : Fin m → I, wt w a) = 1 := by
    unfold wt
    rw [← Fintype.prod_sum (fun (_ : Fin m) (i : I) => w i)]
    simp [hs]
  have H : (∑ a, wt w a * ∑ z, F a z) < exp (t * (δ*m)) := by
    simp only [mul_sum]
    rw [sum_comm]
    apply lt_of_le_of_lt (sum_le_sum (fun z _ => h z))
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (entropy n) hd)
    unfold D
    rw [← exp_add]
    exact exp_lt_exp.mpr hm
  have hex : ∃ a, (∑ z, F a z) < exp (t * (δ*m)) := by
    by_contra! hno
    refine H.not_ge ?_
    calc
      _ = ∑ a : Fin m → I, wt w a * exp (t * (δ*m)) := by rw [← sum_mul,hw',one_mul]
      _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hno a)
        (prod_nonneg fun _ _ => hw _)
  obtain ⟨a,ha⟩ := hex
  refine ⟨a,fun z => ?_⟩
  have hF : F a z < exp (t * (δ*m)) :=
    lt_of_le_of_lt (single_le_sum (f := F a)
      (fun _ _ => add_nonneg (exp_nonneg _) (exp_nonneg _)) (mem_univ z)) ha
  have hu := exp_lt_exp.mp (lt_of_le_of_lt (le_add_of_nonneg_right (exp_nonneg _)) hF)
  have hl := exp_lt_exp.mp (lt_of_le_of_lt (le_add_of_nonneg_left (exp_nonneg _)) hF)
  rw [neg_mul,← mul_neg] at hl
  exact abs_le.mpr ⟨neg_le.mp (le_of_mul_le_mul_left hl.le ht),
    le_of_mul_le_mul_left hu.le ht⟩

lemma parameters (n : ℕ) (hB : 1 ≤ B) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ (m : ℕ) (t : ℝ), 0 < (m:ℝ) ∧ (m:ℝ) ≤ 100 * (n+1) * B^2 / δ^2 ∧
    0 < t ∧ t * (2*B) ≤ 1 ∧ n+1 + m*(t*(2*B))^2 < t * (δ*m) := by
  have hB0 := zero_lt_one.trans_le hB
  let m := ⌈32 * (n+1) * B^2 / δ^2⌉₊
  have hm : 32 * (n+1) * B^2 / δ^2 ≤ (m:ℝ) := Nat.le_ceil _
  let t := δ / (8 * B^2)
  refine ⟨m,t,lt_of_lt_of_le (by positivity) hm,?_,by unfold t; positivity,?_,?_⟩
  · have hs : δ^2 ≤ (n+1) * B^2 := by
      apply le_trans (pow_le_pow_left₀ hδ.le (hδ'.trans hB) 2)
      exact le_mul_of_one_le_left (sq_nonneg _) (by simp)
    refine le_trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ 32*(n+1)*B^2 / δ^2)).le ?_
    field_simp
    linarith only [hs,sq_nonneg δ]
  · unfold t
    field_simp
    linarith
  · rw [div_le_iff₀ (by positivity)] at hm
    unfold t
    field_simp
    linarith only [hm,mul_pos (by positivity : 0 < (n:ℝ)+1) (pow_pos hB0 2)]

end Sampling

/-- Approximate a degree-d Walsh polynomial by a sum of at most
100 (n+1) B²/δ² characters, keeping degree at most d. -/
theorem sample_root {n d : ℕ} {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (f : Word n → ℝ) (hs : ∀ s : Mask n, d < s.card → fourier f s = 0)
    (hm : (∑ s, |fourier f s|) ≤ B) :
    ∃ m : ℕ, (m:ℝ) ≤ 100 * (n+1) * B^2 / δ^2 ∧
    ∃ (s : Fin m → Mask n) (a : Fin m → ℝ), (∀ i, (s i).card ≤ d) ∧
    ∀ z : Word n, |(∑ i, a i * chi (s i) z) - f z| ≤ δ := by
  have hB0 := zero_lt_one.trans_le hB
  obtain ⟨m,t,hm0,hm',ht,ht',hpar⟩ := Sampling.parameters n hB hδ hδ'
  let M (s : Mask n) := if s.card ≤ d then s else ∅
  let A (s : Mask n) := if fourier f s < 0 then -B else B
  let W (s : Mask n) := |fourier f s| / B
  let w : Option (Mask n) → ℝ := fun i => Option.elim i (1 - ∑ s, W s) W
  let mask : Option (Mask n) → Mask n := fun i => Option.elim i ∅ M
  let amp : Option (Mask n) → ℝ := fun i => Option.elim i 0 A
  have hw : ∀ i, 0 ≤ w i := by
    rintro (_|s)
    · change 0 ≤ 1 - ∑ s, W s
      unfold W
      rw [← sum_div]
      exact sub_nonneg.mpr ((div_le_one hB0).mpr hm)
    · change 0 ≤ |fourier f s| / B
      positivity
  have hsum : ∑ i, w i = 1 := by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ _
  have hprod (s : Mask n) (z : Word n) : W s * (A s * chi (M s) z) =
      fourier f s * chi s z := by
    by_cases h : s.card ≤ d
    · simp only [M,ite_eq_left h,← mul_assoc,W,A]
      split
      · next h' => rw [abs_of_neg h',mul_neg,div_mul_cancel₀ _ hB0.ne',neg_neg]
      · next h' => rw [abs_of_nonneg (le_of_not_gt h'),div_mul_cancel₀ _ hB0.ne']
    · simp [W,hs s (lt_of_not_ge h)]
  let x (i : Option (Mask n)) (z : Word n) := amp i * chi (mask i) z - f z
  have hx (z : Word n) : ∑ i, w i * x i z = 0 := by
    simp only [x,mul_sub,sum_sub_distrib,← sum_mul,hsum,one_mul]
    rw [Fintype.sum_option]
    simp only [w,amp,mask,Option.elim_none,Option.elim_some,zero_mul,mul_zero,zero_add,
      hprod,Swap.inversion,sub_self]
  have hb (i : Option (Mask n)) (z : Word n) : |x i z| ≤ 2*B := by
    have ha : |amp i| ≤ B := by
      cases i
      · exact (show |(0:ℝ)| ≤ B by simpa using hB0.le)
      · rename_i s
        change |A s| ≤ B
        unfold A
        split <;> simp [abs_of_pos hB0]
    apply le_trans (abs_sub _ _)
    rw [abs_mul,Arbitrary.chi_abs,mul_one,two_mul]
    exact add_le_add ha ((Arbitrary.abs_le_fourier f z).trans hm)
  obtain ⟨a,ha⟩ := Sampling.simultaneous w x hw hsum hx hb ht ht' hpar
  refine ⟨m,hm',fun i => mask (a i),fun i => amp (a i) / m,?_,?_⟩
  · intro i
    change (mask (a i)).card ≤ d
    cases a i
    · simp [mask]
    · rename_i s
      change (M s).card ≤ d
      unfold M
      split
      · assumption
      · simp
  · intro z
    have hh := ha z
    simp only [x,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    simp_rw [div_mul_eq_mul_div,← sum_div]
    rw [div_sub' hm0.ne',abs_div,abs_of_pos hm0,div_le_iff₀ hm0]
    exact hh

end CliquePSD
