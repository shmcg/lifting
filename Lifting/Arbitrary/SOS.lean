import Lifting.Arbitrary.SOSFiber
import Lifting.Balanced.SOSConverse

/-! Transfer of Gram smoothing to arbitrary biregular two-color gadgets. -/
noncomputable section
open scoped BigOperators MatrixOrder
open Matrix Finset
namespace Arbitrary
open Balanced (Word fourier)
open Balanced.Swap (Mat SOS)
variable {X Y : Type} [Fintype X] [Fintype Y]
/-- The approximating sum of squares may depend on the cutoff d. -/
def SOSRecovery (G : Gadget X Y) (C c : ℝ) : Prop :=
  ∀ {n r d : ℕ} (A : (Fin n → X) → Mat (Fin r)) (B : (Fin n → Y) → Mat (Fin r))
    {L : ℝ}, (∀ x, (A x).PosSemidef) → (∀ y, (B y).PosSemidef) →
    (∀ x y, (A x * B y).trace ≤ L) → 0 ≤ L →
    ∃ q, SOS d q ∧
      (∑ s, |fourier (fun z => profile G (fun x y => (A x * B y).trace) z - q z) s|) ≤
      C * Real.exp (-c * d) * (r * L)

namespace Transfer
export Balanced.Swap (GramSmooth corr_gram_sos)

variable {n d : ℕ} [Nonempty X] [Nonempty Y] {r : ℕ} {ε L : ℝ}

/-- Swap transfer, including normalization and the exact rank factor. -/
theorem recover (G : Gadget X Y) [Regular G]
    (A : (Fin n → X) → Mat (Fin r)) (B : (Fin n → Y) → Mat (Fin r))
    (hA : ∀ x, (A x).PosSemidef) (hB : ∀ y, (B y).PosSemidef)
    (hM : ∀ x y, (A x * B y).trace ≤ L) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hs : GramSmooth G n r d ε) :
    ∃ q, SOS d q ∧
      (∑ s, |fourier (fun z => profile G (fun x y => (A x * B y).trace) z - q z) s|) ≤
      ε * (r * L) :=
  Balanced.Swap.recover_of_channel G A B hA hB hM hL hε hs

end Transfer
end Arbitrary
