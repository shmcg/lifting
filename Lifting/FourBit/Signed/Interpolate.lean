module

public import Lifting.FourBit.Signed.CharacterBound
public import Lifting.FourBit.Signed.Knots
public import Lifting.FourBit.Signed.Lagrange

/-!
# Interpolation on a symmetric promise

The two recovered moments P and Q satisfy 0 ≤ Q ≤ fP on the promise.
We interpolate the layer averages of Q at alternating prescribed weights.
Alternation bounds the interpolation terms by a single divided difference
of P. An additional knot bounds the remainder by a divided difference of Q.
-/

@[expose] public section
noncomputable section
namespace FourBit.Signed
open Finset
open scoped BigOperators

variable {n d : ℕ} {T : Finset ℕ} {f : ℕ → ℝ}

private def roots (T : Finset ℕ) (w : ℕ) : ℝ := ∏ t ∈ T, ((w:ℝ) - t)

private lemma mean_roots (ht : ∀ t ∈ T, t ≤ n) :
    (𝔼 z : Mask n, |roots T (weight z)|) ≤ price n T.card := by
  simp only [roots, abs_prod]
  exact distances T ht

private lemma compare_layer (P Q : Mask n → ℝ) (hn : ∀ z, 0 ≤ Q z)
    (h : ∀ z, f (weight z) ≠ 0 → Q z ≤ f (weight z) * P z)
    (t : ℕ) (ht : f t ≠ 0) :
    0 ≤ layer Q t ∧ layer Q t ≤ f t * layer P t := by
  constructor
  · exact div_nonneg (sum_nonneg fun z _ => by split; exact hn z; exact le_rfl) (by positivity)
  rw [← layer_scale]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro z _
  split
  · next e => subst t; exact h z ht
  · exact le_rfl

private lemma compare_dd (hf : alternates f T) (P Q : Mask n → ℝ)
    (hn : ∀ z, 0 ≤ Q z) (h : ∀ z, f (weight z) ≠ 0 → Q z ≤ f (weight z) * P z) :
    ∑ t ∈ T, |layer Q t / roots (T.erase t) t| ≤ |dd T (layer P)| := by
  obtain ⟨σ,hσ,he⟩ := hf.sign
  have hσ' : σ ≠ 0 := abs_ne_zero.mp (by rw [hσ]; norm_num)
  calc
    _ ≤ σ * dd T (layer P) := by
      rw [dd, mul_sum]
      apply sum_le_sum
      intro t ht
      let D := roots (T.erase t) t
      have hD : D ≠ 0 := denom_ne T t
      have hft : f t = σ * D / |D| := he t ht
      have hft' : f t ≠ 0 := hft.symm ▸ div_ne_zero (mul_ne_zero hσ' hD) (abs_ne_zero.mpr hD)
      obtain ⟨hq,hpq⟩ := compare_layer P Q hn h t hft'
      change |layer Q t / D| ≤ σ * (layer P t / D)
      rw [abs_div, abs_of_nonneg hq]
      refine (div_le_div_of_nonneg_right hpq (abs_nonneg _)).trans_eq ?_
      rw [hft, div_mul_eq_mul_div, div_div, ← sq, sq_abs]
      field_simp
    _ ≤ _ := (le_abs_self _).trans_eq (by rw [abs_mul,hσ,one_mul])

private def interp (T : Finset ℕ) (Q : Mask n → ℝ) (w : ℕ) :=
  ∑ t ∈ T, layer Q t / roots (T.erase t) t * roots (T.erase t) w

private lemma mean_interp (hc : T.card = d+1) (ht : ∀ t ∈ T, t ≤ n)
    (hf : alternates f T) (P Q : Mask n → ℝ)
    (hn : ∀ z, 0 ≤ Q z) (h : ∀ z, f (weight z) ≠ 0 → Q z ≤ f (weight z) * P z) :
    (𝔼 z : Mask n, interp T Q (weight z)) ≤ price n d * |dd T (layer P)| := by
  unfold interp
  rw [expect_sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (compare_dd hf P Q hn h) (price_nn n d))
  rw [mul_sum]
  apply sum_le_sum
  intro t ht'
  have hb := mean_roots (n := n) (T := T.erase t)
    (fun u hu => ht u (mem_of_mem_erase hu))
  rw [card_erase_of_mem ht', hc, Nat.add_sub_cancel] at hb
  rw [mul_comm (price n d)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
  rw [mul_expect]
  refine expect_le_expect fun z _ => ?_
  rw [← abs_mul]
  exact le_abs_self _

private lemma mean_rem (hc : T.card = d+1) (ht : ∀ t ∈ T, t ≤ n)
    (Q : Mask n → ℝ) (hQ : weightedMass 3 Q ≤ 1) :
    3 * 2^d * (𝔼 z : Mask n, (layer Q (weight z) - interp T Q (weight z))) ≤ 1 := by
  let C := price n (d+1)
  have hC : 0 ≤ C := price_nn _ _
  have hr := mean_roots ht
  rw [hc] at hr
  have he : C⁻¹ * C ≤ 1 := by
    rcases hC.eq_or_lt with e|h
    · rw [← e]; norm_num
    · rw [inv_mul_cancel₀ h.ne']
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hC)).trans he)
  rw [mul_expect, mul_expect]
  apply expect_le_expect
  intro z _
  let w := weight z
  change 3 * 2^d * (layer Q w - interp T Q w) ≤ C⁻¹ * |roots T w|
  have heq : layer Q w - interp T Q w = dd (insert w T) (layer Q) * roots T w :=
    lagrange T (layer Q) w
  rw [heq]
  by_cases hw : w ∈ T
  · have hz : roots T w = 0 := prod_eq_zero hw (sub_self _)
    simp [hz]
  have hcard : (insert w T).card = d+1+1 := by rw [card_insert_of_notMem hw, hc]
  have hle : ∀ t ∈ insert w T, t ≤ n := by
    intro t h
    rcases mem_insert.mp h with rfl|ht'
    · exact weight_le z
    · exact ht t ht'
  have hp : 0 < C := by
    have hsub : insert w T ⊆ range (n+1) := fun t h => mem_range.mpr (Nat.lt_succ_of_le (hle t h))
    have hh := card_le_card hsub
    rw [hcard, card_range] at hh
    exact price_pos (by omega)
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : (0:ℝ) ≤ 3 * 2^d)).trans ?_
  rw [abs_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [← one_div, le_div_iff₀ hp, mul_assoc, mul_comm _ C]
  exact dd_price Q hQ hcard hle

/-- A symmetric promise with d sign changes forces the recovered second
moment at gain three to have uniform mean at most 2^(-d). -/
theorem layer_bound (hc : T.card = d+1) (ht : ∀ t ∈ T, t ≤ n) (hf : alternates f T)
    (P Q : Mask n → ℝ) (hP : weightedMass 3 P ≤ 1) (hQ : weightedMass 3 Q ≤ 1)
    (hn : ∀ z, 0 ≤ Q z) (h : ∀ z, f (weight z) ≠ 0 → Q z ≤ f (weight z) * P z) :
    (2:ℝ)^d * (𝔼 z, Q z) ≤ 1 := by
  cases d with
  | zero =>
    let s : Mask n := fun _ => false
    have e := (single_le_sum (f := fun s => (3:ℝ)^weight s * |fourier Q s|)
      (fun s _ => by positivity) (mem_univ s)).trans hQ
    simp [fourier, s, weight, character] at e
    rw [pow_zero, one_mul]
    exact (le_abs_self _).trans e
  | succ d =>
    have hi := mul_le_mul_of_nonneg_left (mean_interp hc ht hf P Q hn h)
      (show (0:ℝ) ≤ 3 * 2^d by positivity)
    have h₁ := hi.trans (dd_price P hP hc ht)
    have h₂ := mean_rem hc ht Q hQ
    rw [expect_sub_distrib, meanLayer] at h₂
    rw [pow_succ] at h₂ ⊢
    linarith only [h₁, h₂]

end FourBit.Signed
