import Lifting.Arbitrary.Signed
import Lifting.Arbitrary.SignedMatrix

/-! Simultaneous choices of the exponent and the base for the exact
positive expansion and conical approximation in Fourier norm. -/
noncomputable section
namespace Arbitrary
open Finset Balanced.Positive
open Balanced (Word chi fourier)
open scoped BigOperators
variable {n : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

namespace Positive
variable {γ r p l : ℝ}

lemma profile_nn (G : Gadget X Y) (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) (z : Word n) :
    0 ≤ profile G (fun x y => u x * v y) z := by
  apply expect_nonneg
  intro x _
  apply expect_nonneg
  intro y _
  refine mul_nonneg (mul_nonneg (hu x) (hv y)) (prod_nonneg ?_)
  intro i _
  exact G.dens_nonneg _ _ _

private lemma arbitrary_clip [Nonempty X] [Nonempty Y] {G : Gadget X Y}
    (S : Step G γ p) (L : FourierBudget G l p) : ClipData G.dens γ l p :=
  ⟨prefix_step S, fun u v => profile_nn G u v, fun u v _ _ => L u v⟩

lemma clip_single [Nonempty X] [Nonempty Y] {G : Gadget X Y}
    (hr : 1 < r) (hγ : r < γ) (hl : r ≤ l)
    (S : Step G γ p) (L : FourierBudget G l p)
    (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) (d : ℕ) :
    Conical d (fun z => cutFourier d (profile G (fun x y => u x * v y)) z +
      eta γ r d * (normp p u * normp p v)) :=
  (arbitrary_clip S L).clip hr hγ hl u v hu hv d

variable [Nonempty X] [Nonempty Y]

lemma approx_all {G : Gadget X Y} {p γ r l : ℝ}
    (hr : 1 < r) (hγ : r < γ) (hl : r ≤ l)
    (S : Step G γ p) (L : FourierBudget G l p) :
    ConicalRecovery G r p (1 + 1/(γ-r)) :=
  (arbitrary_clip S L).approx hr hγ hl

end Positive

/-- The exact expansion and the Fourier approximation can be obtained at one
common p and one common base r > 1, for every word length and cutoff. -/
theorem recovery_of_pairing [Nonempty X] [Nonempty Y] {G : Gadget X Y}
    {Ω : Type} [Fintype Ω] {κ : ℝ} (hκ : 0 ≤ κ) (hlt : κ < 1) (P : Positive.Pairing G Ω κ) :
    ∃ p r B l : ℝ, 1 < p ∧ p < 2 ∧ 1 < r ∧ 0 < B ∧ 1 < l ∧
      PositiveRecovery G r p ∧ ConicalRecovery G r p B ∧ SignedRecovery G l := by
  obtain ⟨p,γ,l,hp,hp',hg,hl,S,L,H⟩ := Positive.calibrated hκ hlt P
  let r := (1 + min γ l)/2
  have hr : 1 < r := by unfold r; linarith [lt_min hg hl]
  have hγ : r < γ := by unfold r; linarith [min_le_left γ l]
  have hl' : r ≤ l := by unfold r; linarith [min_le_right γ l]
  have : 0 < γ-r := by linarith
  refine ⟨p,r,1+1/(γ-r),l,hp,hp',hr,by positivity,hl,?_,Positive.approx_all hr hγ hl' S L,H⟩
  intro n ι _ M u v hu hv h
  obtain ⟨E⟩ := Positive.factorization hp hg S M u v hu hv h
  exact ⟨E.lower_base (by linarith) hγ.le⟩

end Arbitrary
