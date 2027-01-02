import Lifting.Arbitrary.Recovery
import Lifting.Arbitrary.SignedTable
import Lifting.Arbitrary.PositiveTable
import Lifting.Arbitrary.ChannelFive
import Lifting.Arbitrary.BalancedCase

/-!
# Theorem 1 for arbitrary Boolean gadgets

Use independent uniform inputs, uniform conditioning on each actual fiber,
and the ordinary Walsh coefficients of the resulting function. Each row
of the approximation table has its own converse, even if approximation is
only required for positive degree cutoffs. All three rank factors are linear.
The exact positive conclusion uses the sharper rank exponent 1 - 1/p.
-/
noncomputable section
namespace Arbitrary
variable {X Y : Type} [Fintype X] [Fintype Y] (G : Gadget X Y)
section
variable [Nonempty X] [Nonempty Y]

theorem signed_table_iff :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SignedTable G C c) ↔ Combinatorial G := by
  constructor
  · rintro ⟨C,c,hC,hc,H⟩
    exact graph_of_low G (low_of_signedTable hC hc H)
  · intro h
    obtain ⟨l,hl,H⟩ := (signed_iff G).mpr h
    exact ⟨1,Real.log l,one_pos,Real.log_pos hl,signedTable_of_signed hl H⟩

theorem conical_table_iff :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ConicalTable G C c) ↔ Combinatorial G := by
  constructor
  · rintro ⟨C,c,hC,hc,H⟩
    exact graph_of_low G (low_of_conicalTable hC hc H)
  · intro h
    obtain ⟨p,r,B,hp,_,hr,hB,H⟩ := (conical_iff G).mpr h
    exact ⟨B,Real.log r,hB,Real.log_pos hr,conicalTable_of_conical hp hr hB H⟩

theorem sos_table_iff :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SOSTable G C c) ↔ Combinatorial G := by
  constructor
  · rintro ⟨C,c,_,hc,H⟩
    exact graph_of_low G (low_of_sosTable hc H)
  · intro h
    obtain ⟨C,c,hC,hc,H⟩ := (sos_iff G).mpr h
    exact ⟨C,c,hC,hc,sosTable_of_sos H⟩

theorem exact_table_iff :
    (∃ p γ : ℝ, 1 < p ∧ p < 2 ∧ 1 < γ ∧ ExactTable G p γ) ↔ Combinatorial G := by
  constructor
  · rintro ⟨p,γ,hp,_,hγ,H⟩
    exact graph_of_low G (low_of_exactTable hp hγ H)
  · intro h
    obtain ⟨p,γ,hp,hp',hγ,H⟩ := (positive_iff G).mpr h
    exact ⟨p,γ,hp,hp',hγ,exactTable_of_positive hp H⟩

/-- For a balanced gadget, this is exactly the previous rank criterion. -/
theorem balanced_criterion (H : Balanced.Gadget X Y) :
    Combinatorial (ofBalanced H) ↔ 2 ≤ (Matrix.of H.g).rank :=
  (signed_iff (ofBalanced H)).symm.trans (ofBalanced_exists_signed_iff_rank H)
end

/-- The two graphs must each span a connected bipartite graph with constant
degrees on each side. Even the fixed-error rectangle test is equivalent. -/
theorem characterization :
    List.TFAE [
      Combinatorial G,
      Low G,
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SignedTable G C c,
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ConicalTable G C c,
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SOSTable G C c,
      ∃ p γ : ℝ, 1 < p ∧ p < 2 ∧ 1 < γ ∧ ExactTable G p γ] := by
  obtain ⟨x,y,_⟩ := G.onto false
  let : Nonempty X := ⟨x⟩
  let : Nonempty Y := ⟨y⟩
  simp only [low_iff, signed_table_iff, conical_table_iff, sos_table_iff, exact_table_iff]
  simp [List.TFAE]
  exact fun _ hx _ hy => hx.trans hy.symm

/-- A biased gadget satisfying all four statements, with a ten-cycle for color false. -/
theorem five_recovery :
    five.freq false = 2/5 ∧ Combinatorial five ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SignedTable five C c) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ConicalTable five C c) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SOSTable five C c) ∧
    (∃ p γ : ℝ, 1 < p ∧ p < 2 ∧ 1 < γ ∧ ExactTable five p γ) := by
  have h := (good_iff_combinatorial five).mp five_good
  exact ⟨five_bias,h,(signed_table_iff five).mpr h,(conical_table_iff five).mpr h,
    (sos_table_iff five).mpr h,(exact_table_iff five).mpr h⟩

end Arbitrary
