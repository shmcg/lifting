import Lifting.Arbitrary.Noise
import Lifting.Arbitrary.Necessary
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Fourier obstructions at a linear degree cutoff. We use a pair of geometric
weights, avoiding estimates of the binomial tail and any rounding of the cutoff. -/
noncomputable section
namespace Arbitrary.Fourier
open Finset Filter
open Balanced (Word fourier sgn chi weightedMass)
open Balanced.Swap (DegreeLT)
open Balanced.Signed (tensorMean)
open scoped BigOperators

variable {n d : ℕ}

def Hard (C : ℝ) (f : Word n → ℝ) : Prop :=
  ∀ (d : ℕ) (q : Word n → ℝ), DegreeLT (d+1) q →
    (∑ S, |fourier (fun z => f z - q z) S|) ≤ 1/64 → (n : ℝ) ≤ C*d

lemma rate {r B K : ℝ} (hr : 1 < r) (hb : 1 < B) (hk : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, r^n ≤ K*B^d → (n:ℝ) ≤ C*d := by
  have hr' := Real.log_pos hr
  have hb' := Real.log_pos hb
  obtain ⟨N,hN⟩ := exists_nat_gt (2*Real.log K/Real.log r)
  refine ⟨2 * Real.log B / Real.log r, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro d hd
  have hs : 2*Real.log K < n*Real.log r :=
    (div_lt_iff₀ hr').mp (lt_of_lt_of_le hN (by exact_mod_cast hn))
  have hr0 : 0 < r := by linarith
  have hb0 : 0 < B := by linarith
  have h := Real.log_le_log (by positivity) hd
  rw [Real.log_mul hk.ne' (pow_pos hb0 d).ne', Real.log_pow, Real.log_pow] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hr']
  linarith

/-- Mass outside the low degrees must be paid for by the error. -/
lemma compare_mass {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {f q : Word n → ℝ} (hq : DegreeLT (d+1) q)
    (he : (∑ S, |fourier (fun z => f z - q z) S|) ≤ 1/64) :
    (∑ S, |fourier f S|) ≤ 1/64 + (t⁻¹)^d * weightedMass t f := by
  refine le_trans ?_ (add_le_add_left he _)
  rw [weightedMass, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  by_cases hs : s.card ≤ d
  · refine le_add_of_nonneg_of_le (abs_nonneg _) ?_
    rw [← mul_assoc, inv_pow, ← div_eq_inv_mul]
    apply le_mul_of_one_le_left (abs_nonneg _)
    exact (one_le_div (by positivity)).mpr (pow_le_pow_of_le_one ht.le ht1 hs)
  · have hz := high_zero hq s (Nat.lt_of_not_ge hs)
    have heq : fourier (fun z => f z - q z) s = fourier f s := by
      simp only [fourier, sub_mul, expect_sub_distrib] at hz ⊢
      rw [hz, sub_zero]
    rw [heq]
    exact le_add_of_nonneg_right (by positivity)

lemma bound_mass (f : Word n → ℝ) (hf : ∀ z, |f z| ≤ 1) {t : ℝ} (ht : 0 < t) :
    weightedMass t f ≤ (1+t)^n := by
  have hm : (1+t)^n = ∑ s : Finset (Fin n), t^s.card := by
    simpa only [prod_const, card_univ, Fintype.card_fin, one_pow, mul_one, add_comm t] using
      Fintype.prod_add (fun _ : Fin n => t) (fun _ => 1)
  rw [hm]
  refine sum_le_sum fun s _ => mul_le_of_le_one_right (by positivity) ?_
  have le1 (z : Word n) : |f z * chi s z| ≤ 1 := by simpa [abs_mul,chi_abs] using hf z
  apply abs_le.mpr
  constructor
  · exact le_expect univ_nonempty fun z _ => (abs_le.mp (le1 z)).1
  · exact expect_le univ_nonempty fun z _ => (abs_le.mp (le1 z)).2

lemma large_mass {R k : ℝ} (hr : 1 < R) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ f : Word n → ℝ,
      (∀ z, |f z| ≤ 1) → k*R^n ≤ (∑ S, |fourier f S|) → Hard C f := by
  let t := min ((R-1)/2) (1/2)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ht2 : 1+t < R := by linarith [show t ≤ (R-1)/2 from min_le_left _ _]
  obtain ⟨C,hC,hN⟩ := rate (r := R/(1+t)) (B := t⁻¹) (K := 2/k)
    ((one_lt_div (by positivity)).mpr ht2) ((one_lt_inv₀ ht).mpr ht1) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [hN] with n hn
  intro f hf hbig d q hq he
  have a := hbig.trans ((compare_mass ht ht1.le hq he).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (bound_mass f hf ht) (by positivity)) _))
  have b : 1 ≤ (t⁻¹)^d * (1+t)^n :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ ((one_lt_inv₀ ht).mpr ht1).le)
      (one_le_pow₀ (by linarith))
  apply hn
  rw [div_pow, div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hk]
  linarith

/-- Fourier transform of a product of affine one-letter functions. -/
lemma affine_prod (a b : Fin n → ℝ) (S : Finset (Fin n)) :
    fourier (fun z => ∏ i, (a i + b i * sgn (z i))) S =
      (∏ i ∈ S, b i) * ∏ i ∈ Sᶜ, a i := by
  have hc (z : Word n) : chi S z = ∏ i, if i ∈ S then sgn (z i) else 1 := by
    rw [Fintype.prod_ite_mem]; rfl
  let F := fun (i : Fin n) (e : Bool) =>
    (a i + b i * sgn e) * (if i ∈ S then sgn e else 1)
  have ha (i : Fin n) : (𝔼 e, F i e) = if i ∈ S then b i else a i := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
    by_cases h : i ∈ S <;> simp [F,h,sgn]; ring
  simp only [fourier,hc,← prod_mul_distrib]
  change (𝔼 z : Word n, ∏ i, F i (z i)) = _
  rw [tensorMean]
  simp_rw [ha]
  rw [prod_ite]
  simp [compl_eq_univ_sdiff,sdiff_eq_filter]

end Arbitrary.Fourier
