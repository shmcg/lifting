import Lifting.Balanced.Characterization
import Lifting.Arbitrary.Graph
import Lifting.Arbitrary.Expansion
import Lifting.Arbitrary.SOS

/-! # Specialization to balanced sign matrices

Encode −1 by true and +1 by false. Both colors have frequency 1/2, so
the normalized edge density is exactly the balanced density. In particular,
there is no change of constants in any of the analytic recovery statements.
-/
noncomputable section
open Finset
open Balanced (sgn)
open scoped BigOperators
namespace Arbitrary
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
variable (H : Balanced.Gadget X Y)

def ofBalanced : Gadget X Y where
  g x y := decide (H.g x y = -1)
  onto := by
    intro b
    obtain ⟨a,ha⟩ := Balanced.fiber_nonempty H (n := 1) (fun _ => b)
    have he := (mem_filter.mp ha).2 0
    refine ⟨a.1 0, a.2 0, ?_⟩
    cases b <;> norm_num [he, sgn]

lemma ofBalanced_edge (b : Bool) (x : X) (y : Y) :
    (ofBalanced H).edge b x y = (1 + sgn b * H.g x y) / 2 := by
  rcases H.sign x y with h|h <;> cases b <;> norm_num [Gadget.edge, ofBalanced, h, sgn]

lemma ofBalanced_freq (b : Bool) : (ofBalanced H).freq b = 1/2 := by
  simp only [Gadget.freq, ofBalanced_edge, ← expect_div, expect_add_distrib, ← mul_expect,
    H.row, Fintype.expect_const, mul_zero, add_zero]

lemma ofBalanced_dens (b : Bool) (x : X) (y : Y) :
    (ofBalanced H).dens b x y = 1 + sgn b * H.g x y := by
  rw [Gadget.dens, ofBalanced_edge, ofBalanced_freq]
  ring

instance ofBalanced_regular : Regular (ofBalanced H) where
  row b x := by
    simp only [ofBalanced_dens, expect_add_distrib, ← mul_expect, H.row,
      Fintype.expect_const, mul_zero, add_zero]
  col b y := by
    simp only [ofBalanced_dens, expect_add_distrib, ← mul_expect, H.col,
      Fintype.expect_const, mul_zero, add_zero]

theorem profile_ofBalanced {n : ℕ} (M : (Fin n → X) → (Fin n → Y) → ℝ) :
    profile (ofBalanced H) M = Balanced.profile H M := by
  funext z
  simp only [profile, ofBalanced_dens, Balanced.profile]

theorem ofBalanced_signed_iff (l : ℝ) :
    SignedRecovery (ofBalanced H) l ↔ Balanced.SignedRecovery H l := by
  simp only [SignedRecovery, profile_ofBalanced, Balanced.SignedRecovery]

theorem ofBalanced_positive_iff (γ p : ℝ) :
    PositiveRecovery (ofBalanced H) γ p ↔ Balanced.PositiveRecovery H γ p := by
  simp only [PositiveRecovery, profile_ofBalanced, Balanced.PositiveRecovery]

theorem ofBalanced_conical_iff (r p B : ℝ) :
    ConicalRecovery (ofBalanced H) r p B ↔ Balanced.ConicalRecovery H r p B := by
  simp only [ConicalRecovery, profile_ofBalanced, Balanced.ConicalRecovery]

theorem ofBalanced_sos_iff (C c : ℝ) :
    SOSRecovery (ofBalanced H) C c ↔ Balanced.SOSRecovery H C c := by
  simp only [SOSRecovery, profile_ofBalanced, Balanced.SOSRecovery]

theorem ofBalanced_exists_signed_iff_rank :
    (∃ l : ℝ, 1 < l ∧ SignedRecovery (ofBalanced H) l) ↔ 2 ≤ (Matrix.of H.g).rank := by
  simp only [ofBalanced_signed_iff, Balanced.exists_signed_iff_rank]

end Arbitrary
