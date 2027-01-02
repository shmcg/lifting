module

public import Lifting.Balanced.SOSChannel

@[expose] public section

/-! Transfer product-channel smoothing to the original conditional mean. -/
noncomputable section
open Finset Matrix
open scoped BigOperators MatrixOrder
namespace Balanced
open Swap
namespace Gadget
variable {X Y : Type} [Fintype X] [Fintype Y] {n r d : ℕ} {J : Type}
variable (G : Gadget X Y)

lemma post_product (w : Pairs n Y) (x : Fin n → X) :
    density G w * (∏ i, G.posterior (w i) (x i)) = unif (Fin n → X) * Swap.kernel G x w := by
  unfold density Swap.kernel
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
    Swap.energy (density G) (fun w p => smooth G (fun x => flat (A x)) w p -
      flat ((H w)ᴴ * H w) p) =
    ∑ w : Pairs n Y, (∏ i, G.obs (w i)) *
      frobSq ((∑ x : Fin n → X, (∏ i, G.posterior (w i) (x i)) • A x)
        - (H w)ᴴ * H w) := by
  unfold Swap.energy
  rw [← unif_mean]
  refine sum_congr rfl fun w _ => ?_
  simp only [obs, prod_mul_distrib,unif_word, mul_assoc]
  change _ = unif (Pairs n Y) * (density G w * _)
  by_cases hw : density G w = 0
  · rw [hw, zero_mul, zero_mul]
  · rw [Fintype.sum_prod_type]
    simp only [G.post_entry w hw, frobSq, Matrix.sub_apply, flat]

variable [Nonempty X] [Nonempty Y]
theorem smooth_of_estimate {l C c : ℝ} (hl : 1 < l) (hs : Spectral G.flip l)
    (he : @SmoothLift.Estimate (G.pairedSystem hl hs) C c) (n r d : ℕ) :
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

theorem recover_of_estimate {l C c : ℝ} (hl : 1 < l) (hs : Spectral G.flip l)
    (hC : 0 < C) (he : @SmoothLift.Estimate (G.pairedSystem hl hs) C c) :
    SOSRecovery G C c := by
  intro n r d A B L hA hB ht hL
  exact recover G A B hA hB ht hL (by positivity) (G.smooth_of_estimate hl hs he n r d)

end Gadget
end Balanced
