module

public import Lifting.FourBit.Recovery
public import Lifting.Conical.Rank

/-!
# Conical degree and nonnegative rank on four bits

Only subcubes meeting the current word are charged. This pointwise estimate
suffices for uniform truncation. We use the same width and indicator as the
general conical lifting results.
-/

@[expose] public section
noncomputable section
namespace FourBit.Positive
open Finset Cslib.Communication
open scoped BigOperators

variable {n : ℕ}

theorem width_eq (a : Cube n) : width a = Conical.width a := by
  induction n with
  | zero => simp [width, Conical.width]
  | succ n ih =>
    rw [width, ih]
    unfold Conical.width
    rw [card_filter, card_filter, Fin.sum_univ_succ]
    cases h : a 0 <;> simp [width1, Fin.tail] <;> rw [card_filter] <;> rfl

theorem hit_eq (a : Cube n) (z : Word n) : hit a z = Conical.subcube a z := by
  induction n with
  | zero => simp [hit, Conical.subcube]
  | succ n ih =>
    rw [hit, ih]
    simp only [lit, Conical.subcube, Fin.forall_fin_succ, Fin.tail]
    split_ifs <;> simp_all
    congr 1

theorem balanced (b : Bool) :
    (𝔼 x, 𝔼 y, if bit x y = b then (2 : ℝ) else 0) = 1 := by
  cases b <;> norm_num [Fintype.expect_eq_sum_div_card, Fin.sum_univ_four, bit]

variable {R : Type} [Fintype R] {u v : R → Side n → ℝ}

/-- Pointwise weighted recovery of a nonnegative factorization. -/
theorem matrix_recovery {M : Side n → Side n → ℝ}
    (hu : ∀ j x, 0 ≤ u j x) (hv : ∀ j y, 0 ≤ v j y)
    (hfac : ∀ x y, M x y = ∑ j, u j x * v j y) :
    ∃ c : Cube n → ℝ, (∀ a, 0 ≤ c a) ∧
      (∀ z, prof M z = ∑ a, c a * Conical.subcube a z) ∧
      ∀ z, (∑ a, gain ^ Conical.width a * (c a * Conical.subcube a z)) ≤
        Real.sqrt (Fintype.card R : ℝ) * Real.sqrt (𝔼 x, 𝔼 y, M x y ^ 2) := by
  choose c hc he hb using fun j => collect (recovery _ _ (hu j) (hv j)).some
  simp only [width_eq, hit_eq] at he hb
  refine ⟨fun a => ∑ j, c j a, fun a => sum_nonneg fun j _ => hc j a, ?_, ?_⟩
  · intro z
    have h := linear (fun _ : R => (1:ℝ)) (fun j x y => u j x * v j y) z
    simp only [one_mul, he, ← hfac] at h
    simp only [h, sum_mul]
    exact sum_comm
  · intro z
    simp only [sum_mul, mul_sum, hfac]
    rw [sum_comm]
    exact (sum_le_sum fun j _ => (hb j z).trans (budget_mul_le_l2 _ _)).trans
      (Conical.factor_budget hu hv)

private theorem truncation {c : Cube n → ℝ} {f : Word n → ℝ} {K : ℝ}
    (hc : ∀ a, 0 ≤ c a) (he : ∀ z, f z = ∑ a, c a * Conical.subcube a z)
    (hb : ∀ z, (∑ a, gain ^ Conical.width a * (c a * Conical.subcube a z)) ≤ K)
    (d : ℕ) (z : Word n) :
    f z - (∑ a with Conical.width a < d, c a * Conical.subcube a z) ∈
      Set.Icc 0 (K / gain ^ d) := by
  have nn (a : Cube n) : 0 ≤ c a * Conical.subcube a z :=
    mul_nonneg (hc a) (hit_eq a z ▸ hit_nn a z)
  have htail : f z - (∑ a with Conical.width a < d, c a * Conical.subcube a z) =
      ∑ a with d ≤ Conical.width a, c a * Conical.subcube a z := by
    apply sub_eq_of_eq_add'
    rw [he]
    simpa only [not_lt] using (sum_filter_add_sum_filter_not univ
      (fun a => Conical.width a < d) (fun a => c a * Conical.subcube a z)).symm
  rw [htail]
  refine ⟨sum_nonneg (fun a _ => nn a), (le_div_iff₀ (pow_pos (zero_lt_one.trans gain_gt) d)).mpr ?_⟩
  rw [mul_comm]
  exact (Conical.sum_ge_width_le gain_gt.le nn d).trans (hb z)

private theorem error_on_fiber {f : Word n → ℝ} {M : Side n → Side n → ℝ} {ξ : ℝ}
    (herr : ∀ x y, |f (word x y) - M x y| ≤ ξ) (z : Word n) :
    |f z - prof M z| ≤ ξ := by
  have h y e := herr (sampleWord y z e) y
  simp only [word_sampleWord, abs_sub_le_iff, sub_le_iff_le_add] at h
  rw [prof_eq_sample, abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  constructor
  · simpa only [expect_add_distrib, Fintype.expect_const] using
      (expect_le_expect (s := univ) fun y _ =>
        expect_le_expect (s := univ) fun e _ => (h y e).1)
  · simpa only [Fintype.expect_const] using
      (expect_le_expect (s := univ) fun y _ =>
        expect_le_expect (s := univ) fun e _ => (h y e).2)

/-- Approximate conical degree lifts to approximate nonnegative rank for a single
copy of the four-bit table per output. The rank is the number of factors. -/
theorem conical_lifting {f : Word n → ℝ} {M : Side n → Side n → ℝ}
    {δ ξ : ℝ} {d : ℕ} (hξ : 0 ≤ ξ) (hδ : ξ ≤ δ)
    (hwidth : ∀ c : Cube n → ℝ, (∀ a, 0 ≤ c a) →
      ∃ z, δ ≤ |f z - ∑ a with Conical.width a < d, c a * Conical.subcube a z|)
    (hu : ∀ j x, 0 ≤ u j x) (hv : ∀ j y, 0 ≤ v j y)
    (hfac : ∀ x y, M x y = ∑ j, u j x * v j y)
    (herr : ∀ x y, |f (word x y) - M x y| ≤ ξ) :
    gain ^ (2 * d) * (δ - ξ) ^ 2 ≤
      (Fintype.card R : ℝ) * (Real.sqrt (𝔼 z, f z ^ 2) + ξ) ^ 2 := by
  obtain ⟨c, hc, heq, hcost⟩ := matrix_recovery hu hv hfac
  obtain ⟨z, hz⟩ := hwidth c hc
  have her := truncation hc heq hcost d z
  have hgap := hz.trans (abs_sub_le (f z) (prof M z) _)
  rw [abs_of_nonneg her.1] at hgap
  have hp := pow_pos (zero_lt_one.trans gain_gt) d
  have hbound := (le_div_iff₀ hp).mp (sub_le_iff_le_add'.mpr
    (hgap.trans (add_le_add (error_on_fiber herr z) her.2)))
  rw [mul_comm (δ - ξ)] at hbound
  have hs := pow_le_pow_left₀ (mul_nonneg hp.le (sub_nonneg.mpr hδ)) hbound 2
  rw [mul_pow, ← pow_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _),
    Nat.mul_comm d] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (Conical.expect_sq_le_of_approx_lift (f := f) (M := M) balanced hξ herr) (Nat.cast_nonneg _))

end FourBit.Positive
