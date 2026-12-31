import Lifting.Balanced.Fiber
import Lifting.Balanced.PositiveApprox
import Lifting.Balanced.SignedMatrix
import Lifting.Balanced.SignedConverse
import Lifting.Balanced.SOSMain
import Lifting.Balanced.Six
import Mathlib.Data.List.TFAE

/-!
# Which balanced gadgets admit analytic recovery?

The spectral condition is the strict contraction of the signed matrix
on probability L². The matrix norm and the ranks refer to the signs.
The exponential bases and rates are chosen before the number of coordinates.
-/
noncomputable section
open Finset
open scoped BigOperators
namespace Balanced
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
variable (G : Gadget X Y)

/-- Operator norm at most ρ on the uniform probability spaces. -/
def NormBound (ρ : ℝ) : Prop :=
  ∀ v : Y → ℝ, (𝔼 x, (𝔼 y, G.g x y * v y)^2) ≤ ρ^2 * (𝔼 y, v y ^ 2)

omit [Nonempty X] in
lemma spectral_iff_norm {ρ : ℝ} (hρ : 0 < ρ) :
    Spectral G ρ⁻¹ ↔ NormBound G ρ := by
  constructor
  · intro hs v
    have h := hs v
    simp only [mul_pow, inv_pow, ← mul_expect] at h
    have h' := (le_add_of_nonneg_left (sq_nonneg _)).trans h
    exact (inv_mul_le_iff₀ (sq_pos_of_pos hρ)).mp h'
  · intro h v
    let m := 𝔼 y, v y
    have h0 := h (fun y => v y - m)
    have he (x : X) : (𝔼 y, G.g x y * (v y - m)) = (𝔼 y, G.g x y * v y) := by
      simp only [mul_sub, expect_sub_distrib, ← expect_mul, G.row, zero_mul, sub_zero]
    have hv : (𝔼 y, (v y - m)^2) = (𝔼 y, v y^2) - m^2 := by
      simp only [sub_sq,expect_add_distrib,expect_sub_distrib, ← expect_mul, ← mul_expect,
        Fintype.expect_const]
      unfold m
      ring
    simp only [he,hv] at h0
    simp only [mul_pow, inv_pow, ← mul_expect]
    have ht := (inv_mul_le_iff₀ (sq_pos_of_pos hρ)).mpr h0
    exact (le_sub_iff_add_le'.mp ht)

omit [Nonempty X] in
theorem norm_gap_iff_spectral :
    (∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ NormBound G ρ) ↔ (∃ l : ℝ, 1 < l ∧ Spectral G l) := by
  constructor
  · rintro ⟨ρ,hp,hl,h⟩
    exact ⟨ρ⁻¹,(one_lt_inv₀ hp).mpr hl,(spectral_iff_norm G hp).mpr h⟩
  · rintro ⟨l,hl,hs⟩
    have hp : 0 < l⁻¹ := inv_pos.mpr (by linarith)
    refine ⟨l⁻¹,hp,inv_lt_one_of_one_lt₀ hl,(spectral_iff_norm G hp).mp ?_⟩
    rwa [inv_inv]

theorem exists_split_iff_rank :
    (∃ p γ : ℝ, 1 < p ∧ p < 2 ∧ 1 < γ ∧ Positive.Step G γ p) ↔
      2 ≤ (Matrix.of G.g).rank := by
  constructor
  · rintro ⟨p,γ,hp,hp',hg,S⟩
    exact (exists_positive_iff_rank G).mp
      ⟨p,γ,hp,hp',hg,fun _ _ _ => Positive.factorization hp hg S⟩
  · intro h
    obtain ⟨κ,hκ,hl,⟨P⟩⟩ := G.hasPairing ((not_factorable_iff_rank G).mpr h)
    exact Positive.step_of_pairing hκ hl P

/-- The main equivalence. In the last clause the sum of squares is
allowed to vary with the degree cutoff. -/
theorem characterization :
    List.TFAE [
      2 ≤ (Matrix.of G.g).rank,
      ¬ Factorable G,
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ NormBound G ρ,
      ∃ l : ℝ, 1 < l ∧ SignedRecovery G l,
      ∃ p γ : ℝ, 1 < p ∧ p < 2 ∧ 1 < γ ∧ Positive.Step G γ p,
      ∃ p γ : ℝ, 1 < p ∧ p < 2 ∧ 1 < γ ∧ PositiveRecovery G γ p,
      ∃ p r B : ℝ, 1 < p ∧ p < 2 ∧ 1 < r ∧ 0 < B ∧ ConicalRecovery G r p B,
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SOSRecovery G C c] := by
  simp only [norm_gap_iff_spectral, exists_spectral_iff, not_factorable_iff_rank,
    exists_signed_iff_rank, exists_split_iff_rank, exists_positive_iff_rank,
    exists_conical_iff_rank, exists_sos_iff_rank]
  simp [List.TFAE]
  exact fun _ hx _ hy => hx.trans hy.symm

theorem positive_iff_sos :
    (∃ p γ : ℝ, 1 < p ∧ p < 2 ∧ 1 < γ ∧ PositiveRecovery G γ p) ↔
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SOSRecovery G C c) :=
  (exists_positive_iff_rank G).trans (exists_sos_iff_rank G).symm

/-- A six-letter example where no column has a complementary partner. -/
theorem six_recovery :
    (∀ y z, ¬ ∀ x, six.g x z = -six.g x y) ∧
    (∃ l : ℝ, 1 < l ∧ SignedRecovery six l) ∧
    (∃ p γ : ℝ, 1 < p ∧ p < 2 ∧ 1 < γ ∧ PositiveRecovery six γ p) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SOSRecovery six C c) :=
  ⟨six_no_complement, (exists_signed_iff_rank six).mpr six_rank,
    (exists_positive_iff_rank six).mpr six_rank, (exists_sos_iff_rank six).mpr six_rank⟩

end Balanced
