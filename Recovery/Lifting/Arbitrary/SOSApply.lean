import Lifting.Arbitrary.SOSChannel
import Lifting.Arbitrary.SOS
import Lifting.Arbitrary.Gap
import Lifting.Balanced.SOSEnd

/-! Transfer product-channel smoothing to the original conditional mean. -/
noncomputable section
open Finset Matrix
open scoped BigOperators MatrixOrder
namespace Arbitrary
open Balanced.Swap (Mat Pairs flat frobSq)
open Transfer
namespace Gadget
variable {X Y : Type} [Fintype X] [Fintype Y] {n r d : ℕ} {J : Type}
variable (G : Gadget X Y)

lemma post_product (w : Pairs n Y) (x : Fin n → X) :
    density G w * (∏ i, G.posterior (w i) (x i)) = unif (Fin n → X) * Transfer.kernel G x w := by
  unfold density Transfer.kernel
  rw [← prod_mul_distrib]
  simp only [G.post_mul, prod_mul_distrib, unif_word]

lemma post_entry (w : Pairs n Y) (hw : density G w ≠ 0)
    (A : (Fin n → X) → Mat (Fin r)) (i j : Fin r) :
    smooth G (fun x => flat (A x)) w (i,j) =
    (∑ x : Fin n → X, (∏ k, G.posterior (w k) (x k)) • A x) i j := by
  apply mul_left_cancel₀ hw
  rw [smooth_eq, ← unif_mean, Matrix.sum_apply, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc (density G w), G.post_product]
  simp only [flat, mul_assoc]

lemma energy_eq [Fintype J] (A : (Fin n → X) → Mat (Fin r))
    (H : Pairs n Y → Matrix J (Fin r) ℝ) :
    Balanced.Swap.energy (density G) (fun w p => smooth G (fun x => flat (A x)) w p -
      flat ((H w)ᴴ * H w) p) =
    ∑ w : Pairs n Y, (∏ i, G.obs (w i)) *
      frobSq ((∑ x : Fin n → X, (∏ i, G.posterior (w i) (x i)) • A x)
        - (H w)ᴴ * H w) := by
  unfold Balanced.Swap.energy
  rw [← unif_mean]
  refine sum_congr rfl fun w _ => ?_
  simp only [obs, prod_mul_distrib,unif_word, mul_assoc]
  change _ = unif (Pairs n Y) * (density G w * _)
  by_cases hw : density G w = 0
  · rw [hw, zero_mul, zero_mul]
  · rw [Fintype.sum_prod_type]
    simp only [G.post_entry w hw, frobSq, Matrix.sub_apply, flat]

variable [Nonempty X] [Nonempty Y] [Regular G]
theorem smooth_of_estimate {C c : ℝ} {k : ℝ} (hk : 0 < k) (hk' : k < 1)
    (hs : ∀ u, (𝔼 w, G.mass w * (G.cond u w)^2) ≤ (𝔼 x, u x)^2 + k * Balanced.variance u)
    (he : @SmoothLift.Estimate (G.pairedSystem hk hk' hs) C c) (n r d : ℕ) :
    GramSmooth G n r d (C * Real.exp (-c*d)) := by
  intro A hA ht
  obtain ⟨J,j,H,hH,hE⟩ := he n r d A hA ht
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J,fun w => (H w).submatrix e id,fun i k => hH (e i) k,?_⟩
  have eq (w : Pairs n Y) :
      ((H w).submatrix e id)ᴴ * (H w).submatrix e id = (H w)ᴴ * H w := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    rfl
  simp only [eq]
  exact le_trans (G.energy_eq A H).le hE

theorem recover_of_estimate {C c : ℝ} {k : ℝ} (hk : 0 < k) (hk' : k < 1)
    (hs : ∀ u, (𝔼 w, G.mass w * (G.cond u w)^2) ≤ (𝔼 x, u x)^2 + k * Balanced.variance u)
    (hC : 0 < C) (he : @SmoothLift.Estimate (G.pairedSystem hk hk' hs) C c) :
    SOSRecovery G C c := by
  intro n r d A B L hA hB ht hL
  exact recover G A B hA hB ht hL (by positivity) (G.smooth_of_estimate hk hk' hs he n r d)

theorem exists_sos (hc : ∀ b, Connected G b) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SOSRecovery G C c := by
  obtain ⟨k,hk,hk',hs⟩ := G.paired_contraction hc
  let S := G.pairedSystem hk hk' hs
  obtain ⟨C,c,hC,hc',h⟩ := SmoothLift.smoothing_uniform S.lt
  exact ⟨C,c,hC,hc',G.recover_of_estimate hk hk' hs hC (h S rfl)⟩

end Gadget
end Arbitrary
