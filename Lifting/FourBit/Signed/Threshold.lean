module

public import Lifting.FourBit.Signed.Simulation
public import Lifting.FourBit.Signed.Knots
public import Lifting.FourBit.Signed.Nine
public import Lifting.FourBit.Signed.Interpolate

/-!
# Sign rank of the four-bit lift of a partial symmetric function

Choose a short interval of Hamming weights, simulate one signed nine-address
selector per block, and apply the interpolation bound to its two moments.
-/

@[expose] public section

noncomputable section

namespace FourBit.Signed

open Finset SOSLift.Gadget
open scoped BigOperators

/-- A partial symmetric sign function alternating on d+1 prescribed layers forces
sign rank at least two to the power ⌊d/9⌋ after lifting. The zero values of f
mark the layers with no prescribed sign. The selected layers may have arbitrary gaps. -/
theorem thresholdRank {n d : ℕ} {T : Finset ℕ} (f : ℕ → ℝ)
    (hf : ∀ w ≤ n, f w ≠ 0 → f w = 1 ∨ f w = -1)
    (hc : T.card = d+1) (ht : ∀ t ∈ T, t ≤ n) (halt : alternates f T)
    (M : Matrix (Word n) (Word n) ℝ)
    (h : ∀ x y, f (weight (word x y)) ≠ 0 → 0 < f (weight (word x y)) * M x y) :
    (2 : ℝ) ^ (d/9) ≤ M.rank := by
  obtain ⟨a,S,ha,hS,htS,hg⟩ := short_interval hc ht halt
  obtain ⟨u,v,huv⟩ := simulate (Nat.mul_div_le n 9) ha
  let F : Mask (n/9) → ℝ := fun z => f (a + weight z)
  have hsign (z : Mask (n/9)) : F z ≠ 0 → F z = 1 ∨ F z = -1 :=
    hf _ ((Nat.add_le_add_left (weight_le z) a).trans ha)
  have hne : ∃ z, F z ≠ 0 := by
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨R,_,hR⟩ := exists_subset_card_eq
      (show w ≤ (univ : Finset (Fin (n/9))).card by simpa using htS w hw)
    refine ⟨fun i => decide (i ∈ R), ?_⟩
    have hw' : weight (fun i => decide (i ∈ R)) = w := by
      simpa only [weight, decide_eq_true_eq, filter_mem_eq_inter, univ_inter] using hR
    obtain ⟨σ,hσ,he⟩ := hg
    have hn : σ ≠ 0 := by rintro rfl; norm_num at hσ
    unfold F
    dsimp only at he
    rw [hw', he w hw]
    exact mul_ne_zero hn (pow_ne_zero _ (by norm_num))
  have hsub (x y) : F (selWord x y) ≠ 0 →
      0 < F (selWord x y) * M.submatrix u v x y := by
    simpa only [F, Matrix.submatrix_apply, huv] using h (u x) (v y)
  obtain ⟨P,Q,hP,hQ,hr,hpos,hPQ⟩ := ninePair F hsign hne (M.submatrix u v) hsub
  have hupper := layer_bound (d := S.card - 1) (by omega : S.card = S.card - 1 + 1)
    htS hg P Q hP hQ hpos hPQ
  have hmean : 0 < 𝔼 z, Q z := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (M.submatrix u v).rank) hn
    linarith
  have hlow : (2 : ℝ)^(S.card - 1) ≤ (M.submatrix u v).rank :=
    le_of_mul_le_mul_right (hupper.trans hr) hmean
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : d/9 ≤ S.card - 1)).trans
    (hlow.trans (Nat.cast_le.mpr (M.rank_submatrix_le u v)))

end FourBit.Signed
