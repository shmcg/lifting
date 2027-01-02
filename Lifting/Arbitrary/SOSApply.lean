import Lifting.Arbitrary.SOSChannel
import Lifting.Arbitrary.SOS
import Lifting.Arbitrary.Gap
import Lifting.Balanced.SOSApply
import Lifting.Balanced.SOSEnd

/-! Transfer product-channel smoothing to the original conditional mean. -/
noncomputable section
open Finset Matrix
open scoped BigOperators MatrixOrder
namespace Arbitrary
open Balanced.Swap (Mat Pairs flat frobSq)
open Transfer
namespace Gadget
variable {X Y : Type} [Fintype X] [Fintype Y] {n r : ℕ} {J : Type} (G : Gadget X Y)

lemma post_product (w : Pairs n Y) (x : Fin n → X) :
    density G w * (∏ i, G.posterior (w i) (x i)) = unif (Fin n → X) * Transfer.kernel G x w :=
  Balanced.Swap.post_product G w x

lemma post_entry (w : Pairs n Y) (hw : density G w ≠ 0)
    (A : (Fin n → X) → Mat (Fin r)) (i j : Fin r) :
    smooth G (fun x => flat (A x)) w (i,j) =
    (∑ x : Fin n → X, (∏ k, G.posterior (w k) (x k)) • A x) i j :=
  Balanced.Swap.post_entry G w hw A i j

lemma energy_eq [Fintype J] (A : (Fin n → X) → Mat (Fin r))
    (H : Pairs n Y → Matrix J (Fin r) ℝ) :
    Balanced.Swap.energy (density G) (fun w p => smooth G (fun x => flat (A x)) w p -
      flat ((H w)ᴴ * H w) p) =
    ∑ w : Pairs n Y, (∏ i, G.obs (w i)) *
      frobSq ((∑ x : Fin n → X, (∏ i, G.posterior (w i) (x i)) • A x)
        - (H w)ᴴ * H w) :=
  Balanced.Swap.energy_eq G A H

variable [Nonempty X] [Nonempty Y] [Regular G]
theorem smooth_of_estimate {C c : ℝ} {k : ℝ} (hk : 0 < k) (hk' : k < 1)
    (hs : ∀ u, (𝔼 w, G.mass w * (G.cond u w)^2) ≤ (𝔼 x, u x)^2 + k * Balanced.variance u)
    (he : @SmoothLift.Estimate (G.pairedSystem hk hk' hs) C c) (n r d : ℕ) :
    GramSmooth G n r d (C * Real.exp (-c*d)) :=
  Balanced.Swap.smooth_of_contraction G hk hk' hs he n r d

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
