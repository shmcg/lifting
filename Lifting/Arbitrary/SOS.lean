import Lifting.Arbitrary.SOSFiber
import Lifting.Balanced.SOSConverse

/-! Transfer of Gram smoothing to arbitrary biregular two-color gadgets. -/
noncomputable section
open scoped BigOperators MatrixOrder
open Matrix Finset
namespace Arbitrary
open Balanced (Word fourier)
open Balanced.Swap (Pairs Mat SOS DegreeLT energy flat rev rev_energy flat_rev gram_sos normalize_PSD act corr)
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
variable {n d : ℕ} {R J : Type} [Fintype R] [Fintype J]
def GramSmooth (G : Gadget X Y) (n r d : ℕ) (ε : ℝ) : Prop :=
  ∀ A : (Fin n → X) → Mat (Fin r), (∀ x, (A x).PosSemidef) → (∀ x, (A x).trace ≤ 1) →
    ∃ (k : ℕ) (H : Pairs n Y → Matrix (Fin k) (Fin r) ℝ),
      (∀ i j, DegreeLT d (fun w => H w i j)) ∧
      energy (density G) (fun w p => smooth G (fun x => flat (A x)) w p -
        flat ((H w)ᴴ * H w) p) ≤ ε ^ 2

theorem corr_gram_sos (G : Gadget X Y) (H : Pairs n Y → Matrix J R ℝ)
    (hH : ∀ i j, DegreeLT d (fun w => H w i j)) (B : (Fin n → Y) → Mat R)
    (hB : ∀ y, (B y).PosSemidef) :
    SOS d (corr (density G) (fun w => flat ((H w)ᴴ * H w)) (fun w => rev (B (first w)))) := by
  unfold corr
  simp only [flat_rev]
  apply SOS.avg
  intro w
  refine .scale (density_nonneg G w) ?_
  refine gram_sos (fun z => H (act z w)) ?_ _ (hB (first w))
  intro i j
  exact (hH i j).comp (fun k (b : Bool) => if b then (w k).swap else w k)


variable [Nonempty X] [Nonempty Y] {r : ℕ} {ε L : ℝ}

/-- Swap transfer, including normalization and the exact rank factor. -/
theorem recover (G : Gadget X Y) [Regular G]
    (A : (Fin n → X) → Mat (Fin r)) (B : (Fin n → Y) → Mat (Fin r))
    (hA : ∀ x, (A x).PosSemidef) (hB : ∀ y, (B y).PosSemidef)
    (hM : ∀ x y, (A x * B y).trace ≤ L) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hs : GramSmooth G n r d ε) :
    ∃ q, SOS d q ∧
      (∑ s, |fourier (fun z => profile G (fun x y => (A x * B y).trace) z - q z) s|) ≤
      ε * (r * L) := by
  obtain ⟨A',B',hA',hB',ha,hb,he⟩ := normalize_PSD A B hA hB hM
  obtain ⟨k,H,hH,he'⟩ := hs A' hA' ha
  refine ⟨_,corr_gram_sos G H hH B' hB',?_⟩
  have ht := profile_transfer G (fun x => flat (A' x)) (fun y => rev (B' y))
    (fun w => flat ((H w)ᴴ * H w))
  simp only [flat_rev, he] at ht
  have hbe : (𝔼 y, ∑ p, rev (B' y) p ^ 2) ≤ (r * L)^2 := by
    refine expect_le univ_nonempty fun y _ => ?_
    refine (rev_energy _ (hB' y)).trans ?_
    exact pow_le_pow_left₀ (hB' y).trace_nonneg (by simpa using hb y) 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact ht.trans (mul_le_mul he' hbe
    (expect_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

end Transfer
end Arbitrary
