import Lifting.Arbitrary.NecDefs
import Lifting.Arbitrary.Low

/-! Noise around a constant word has a univariate Fourier expansion.
A degree bound limits the exponents in this expansion independently of n. -/
noncomputable section
open Finset
open scoped BigOperators
open Balanced (Word chi sgn fourier)
open Balanced.Signed (tensorMean)
open Balanced.Swap (DegreeLT inversion shift fourier_shift)
namespace Arbitrary
variable {n d : ℕ}

lemma high_zero {q : Word n → ℝ} (hq : DegreeLT d q)
    (s : Finset (Fin n)) (hs : d ≤ s.card) : fourier q s = 0 := by
  induction hq with
  | zero => simp [fourier]
  | depends a ha f hf =>
    obtain ⟨i,hi,hia⟩ := not_subset.mp (show ¬s ⊆ a from
      fun h => ha.not_ge (hs.trans (card_le_card h)))
    let t : Word n := fun j => if j = i then true else false
    have h : (fun z => f (shift z t)) = f := by
      funext z
      refine hf _ _ fun j hj => ?_
      have hji : j ≠ i := by rintro rfl; contradiction
      simp [shift, t, hji]
    have ht : chi s t = -1 := by
      unfold chi
      rw [prod_eq_single_of_mem i hi]
      · simp [t,sgn]
      · intro j _ hj; simp [t,hj,sgn]
    have u := fourier_shift f s t
    rw [h,ht] at u
    linarith
  | add _ _ ih ig =>
    simp only [fourier,add_mul,expect_add_distrib] at *
    rw [ih,ig,add_zero]
  | smul a _ ih =>
    simp only [fourier,mul_assoc,← mul_expect] at *
    rw [ih,mul_zero]

lemma noise_character (b : Bool) (t : ℝ) (s : Finset (Fin n)) :
    noiseAt b t (chi s) = chi s (fun _ => b) * (1 - 2*t)^s.card := by
  let f := fun (i : Fin n) (a : Bool) =>
    (if i ∈ s then sgn a else 1) * (if a = b then 2*(1-t) else 2*t)
  have he (i : Fin n) : (𝔼 a, f i a) = if i ∈ s then sgn b * (1 - 2*t) else 1 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
    by_cases hi : i ∈ s <;> cases b <;> simp [f,hi,sgn] <;> ring
  have hp (z : Word n) : chi s z = ∏ i, (if i ∈ s then sgn (z i) else 1) := by
    rw [chi, ← prod_filter]
    simp
  unfold noiseAt
  conv_lhs => simp only [hp, ← prod_mul_distrib]
  change (𝔼 z : Word n, ∏ i, f i (z i)) = _
  rw [tensorMean]
  simp_rw [he]
  rw [← prod_filter]
  simp [chi,mul_pow]

lemma noise_fourier (b : Bool) (t : ℝ) (f : Word n → ℝ) :
    noiseAt b t f = ∑ s, fourier f s * (chi s (fun _ => b) * (1 - 2*t)^s.card) := by
  have h : f = fun z => ∑ s, fourier f s * chi s z := funext (fun z => (inversion f z).symm)
  conv_lhs => rw [h]
  simp only [noiseAt, sum_mul, expect_sum_comm, mul_assoc, ← mul_expect]
  refine sum_congr rfl fun s _ => ?_
  exact congrArg (fun a => fourier f s * a) (noise_character b t s)

lemma noise_zero (b : Bool) (f : Word n → ℝ) : noiseAt b 0 f = f (fun _ => b) := by
  simpa [noise_fourier] using inversion f (fun _ => b)

lemma noise_bound (b : Bool) {t C : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (f : Word n → ℝ)
    (h : ∀ z, |f z| ≤ C) : |noiseAt b t f| ≤ C := by
  let w : Word n → ℝ := fun z => ∏ i, (if z i = b then 2*(1-t) else 2*t)
  have hw (z : Word n) : 0 ≤ w z := prod_nonneg fun i _ => by split <;> linarith
  have hn : (𝔼 z, w z) = 1 := by
    have ht0 := noise_character b t (∅ : Finset (Fin n))
    simp only [noiseAt,chi,prod_empty,one_mul,card_empty,pow_zero] at ht0
    exact ht0
  change |𝔼 z, f z * w z| ≤ C
  have hC : (𝔼 z, C * w z) = C := by rw [← mul_expect, hn, mul_one]
  have hC' : (𝔼 z, -C * w z) = -C := by rw [← mul_expect, hn, mul_one]
  exact abs_le.mpr ⟨hC'.symm.le.trans (expect_le_expect fun z _ =>
    mul_le_mul_of_nonneg_right (abs_le.mp (h z)).1 (hw z)),
    (expect_le_expect fun z _ => mul_le_mul_of_nonneg_right (abs_le.mp (h z)).2 (hw z)).trans hC.le⟩

end Arbitrary
