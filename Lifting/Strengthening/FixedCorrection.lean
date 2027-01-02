import Lifting.Strengthening.FixedLocal
import Lifting.Sparse.Shift

/-!
Turning a Fourier ℓ₁ error into an additive shift costs no additional
coordinates or root degree. The existing SOS recovery uses a strict cutoff
on the root degree, so the final inclusively bounded cone is SOS (d+1).
-/
noncomputable section
namespace Arbitrary.Fixed
open Finset
open Balanced (Word fourier chi)
open Balanced.Swap (DegreeLT SOS inversion)
open Balanced.Positive (Conical cutFourier)
variable {n d D : ℕ} {f q : Word n → ℝ} {δ : ℝ}

private lemma raise_degree (h : DegreeLT d q) (hd : d ≤ D) : DegreeLT D q := by
  induction h with
  | zero => exact .zero
  | depends s hs f hf => exact .depends s (hs.trans_le hd) f hf
  | add _ _ ih ig => exact .add ih ig
  | smul a _ ih => exact .smul a ih

private lemma raise_sos (h : SOS d q) : SOS (d+1) q := by
  induction h with
  | zero => exact .zero
  | square hf => exact .square (raise_degree hf (by omega))
  | add _ _ ih ig => exact .add ih ig
  | scale ha _ ih => exact .scale ha ih

lemma pay_conical (hf : DegreeLT (d+1) f) (hq : Conical d q)
    (he : (∑ s, |fourier (fun z => f z - q z) s|) ≤ δ) :
    Conical d (fun z => f z + δ) := by
  let F := fun z => f z - q z
  have hF : DegreeLT (d+1) F := by
    simpa only [F, sub_eq_add_neg, neg_one_mul] using hf.add (hq.degree.smul (-1))
  have term (s : Finset (Fin n)) :
      Conical d (fun z => fourier F s * chi s z + |fourier F s|) := by
    by_cases hs : s.card ≤ d
    · refine .localTerm s hs _ (fun z => ?_) ?_
      · have h := neg_abs_le (fourier F s * chi s z)
        rw [abs_mul, chi_abs, mul_one] at h
        linarith
      · intro x y e
        have h : chi s x = chi s y :=
          prod_congr rfl fun i hi => congrArg Balanced.sgn (e i hi)
        rw [h]
    · simp only [high_zero hF s (by omega), zero_mul, abs_zero, zero_add]
      exact .const (le_refl _)
  have h := ((Conical.sum univ _ term).add (.const (sub_nonneg.mpr he))).add hq
  convert h using 1
  funext z
  simp only [sum_add_distrib, inversion, F]
  ring

lemma pay_sos (hf : DegreeLT (d+1) f) (hq : SOS d q)
    (he : (∑ s, |fourier (fun z => f z - q z) s|) ≤ δ) :
    SOS (d+1) (fun z => f z + δ) := by
  let F := fun z => f z - q z
  have hF : DegreeLT (2*d+1) F := by
    have h₁ := raise_degree hf (show d+1 ≤ 2*d+1 by omega)
    have h₂ := raise_degree (deg_of_sos hq) (show d+d ≤ 2*d+1 by omega)
    simpa only [F, sub_eq_add_neg, neg_one_mul] using h₁.add (h₂.smul (-1))
  have hcut (z : Word n) : cutFourier (2*d) F z = F z := by
    rw [← inversion F z]
    unfold cutFourier
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : s.card ≤ 2*d
    · simp only [hs, ↓reduceIte]
    · simp only [hs, ↓reduceIte, high_zero hF s (by omega), zero_mul]
  have h := (Sparse.sparse_cut_error (m := 2) (d := d) (f := F)
    (by decide) he).forget.add (raise_sos hq)
  convert h using 1
  funext z
  rw [hcut]
  unfold F
  ring

end Arbitrary.Fixed
