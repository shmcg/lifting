import Lifting.Arbitrary.Graph
import Lifting.Arbitrary.Interpolation
import Lifting.Arbitrary.Necessary
import Lifting.Arbitrary.Pairing
import Lifting.Arbitrary.PositiveFourier
import Lifting.Arbitrary.PositiveMatrix
import Lifting.Arbitrary.SOSApply
import Lifting.Arbitrary.LowPositive
import Lifting.Arbitrary.LowSigned
import Lifting.Arbitrary.LowSOS
import Mathlib.Data.List.TFAE

/-!
# Recovery for arbitrary finite surjective Boolean gadgets

The two graph conditions are purely combinatorial. All constants are chosen
before the number of copies, the rank, the matrix, and the cutoff.
-/
noncomputable section
namespace Arbitrary
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (G : Gadget X Y)

/-- One calibration gives both the exact expansion and Fourier approximation. -/
theorem from_graph (h : Combinatorial G) :
    ∃ p r B l : ℝ, 1 < p ∧ p < 2 ∧ 1 < r ∧ 0 < B ∧ 1 < l ∧
      PositiveRecovery G r p ∧ ConicalRecovery G r p B ∧ SignedRecovery G l := by
  obtain ⟨hreg,hc⟩ := (good_iff_combinatorial G).mpr h
  obtain ⟨κ,hκ,hlt,⟨P⟩⟩ := G.hasPairing hc
  exact recovery_of_pairing hκ hlt P

theorem graph_of_stable (h : Stable G) : Combinatorial G :=
  (good_iff_combinatorial G).mp (good_of_stable G h)

theorem graph_of_low (h : Low G) : Combinatorial G :=
  graph_of_stable G (stable_of_low h)

theorem signed_iff :
    (∃ l : ℝ, 1 < l ∧ SignedRecovery G l) ↔ Combinatorial G := by
  constructor
  · rintro ⟨l,hl,H⟩
    exact graph_of_low G (low_of_signed hl H)
  · intro h
    obtain ⟨_,_,_,l,_,_,_,_,hl,_,_,H⟩ := from_graph G h
    exact ⟨l,hl,H⟩

theorem low_iff : Low G ↔ Combinatorial G := by
  refine ⟨graph_of_low G, fun h => ?_⟩
  obtain ⟨l,hl,H⟩ := (signed_iff G).mpr h
  exact low_of_signed hl H

theorem stable_iff : Stable G ↔ Combinatorial G :=
  ⟨graph_of_stable G, fun h => stable_of_low ((low_iff G).mpr h)⟩

theorem positive_iff :
    (∃ p γ : ℝ, 1 < p ∧ p < 2 ∧ 1 < γ ∧ PositiveRecovery G γ p) ↔
      Combinatorial G := by
  constructor
  · rintro ⟨p,γ,hp,_,hγ,H⟩
    exact graph_of_low G (low_of_positive hp hγ H)
  · intro h
    obtain ⟨p,r,_,_,hp,hp',hr,_,_,H,_,_⟩ := from_graph G h
    exact ⟨p,r,hp,hp',hr,H⟩

theorem step_iff :
    (∃ p γ : ℝ, 1 < p ∧ p < 2 ∧ 1 < γ ∧ Positive.Step G γ p) ↔
      Combinatorial G := by
  constructor
  · rintro ⟨p,γ,hp,hp',hg,S⟩
    exact (positive_iff G).mp
      ⟨p,γ,hp,hp',hg,fun _ _ _ => Positive.factorization hp hg S⟩
  · intro h
    obtain ⟨hreg,hc⟩ := (good_iff_combinatorial G).mpr h
    obtain ⟨κ,hκ,hlt,⟨P⟩⟩ := G.hasPairing hc
    obtain ⟨p,γ,_,hp,hp',hg,_,S,_,_⟩ := Positive.calibrated hκ hlt P
    exact ⟨p,γ,hp,hp',hg,S⟩

theorem conical_iff :
    (∃ p r B : ℝ, 1 < p ∧ p < 2 ∧ 1 < r ∧ 0 < B ∧ ConicalRecovery G r p B) ↔
      Combinatorial G := by
  constructor
  · rintro ⟨p,r,B,hp,_,hr,hB,H⟩
    exact graph_of_low G (low_of_conical hp hr hB H)
  · intro h
    obtain ⟨p,r,B,_,hp,hp',hr,hB,_,_,H,_⟩ := from_graph G h
    exact ⟨p,r,B,hp,hp',hr,hB,H⟩

theorem sos_iff :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SOSRecovery G C c) ↔ Combinatorial G := by
  constructor
  · rintro ⟨C,c,_,hc,H⟩
    exact graph_of_low G (low_of_sos hc H)
  · intro h
    obtain ⟨hreg,hc⟩ := (good_iff_combinatorial G).mpr h
    exact G.exists_sos hc

/-- The equivalent factorization and one-letter versions. -/
theorem strong_characterization :
    List.TFAE [
      Combinatorial G,
      Stable G,
      Low G,
      ∃ l : ℝ, 1 < l ∧ SignedRecovery G l,
      ∃ p γ : ℝ, 1 < p ∧ p < 2 ∧ 1 < γ ∧ Positive.Step G γ p,
      ∃ p γ : ℝ, 1 < p ∧ p < 2 ∧ 1 < γ ∧ PositiveRecovery G γ p,
      ∃ p r B : ℝ, 1 < p ∧ p < 2 ∧ 1 < r ∧ 0 < B ∧ ConicalRecovery G r p B,
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SOSRecovery G C c] := by
  simp only [stable_iff, low_iff, signed_iff, step_iff, positive_iff, conical_iff, sos_iff]
  simp [List.TFAE]
  exact fun _ hx _ hy => hx.trans hy.symm

end Arbitrary
