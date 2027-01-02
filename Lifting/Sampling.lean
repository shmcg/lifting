import Lifting.Sampling.Forward
import Lifting.Sampling.Reverse
import Lifting.Sampling.Variation

/-!
# Two-way lifting for quantum sampling

The gadget has two connected biregular color graphs. All probabilities
are on finite sets. Q counts transmitted qubits, U charges the union of
Walsh supports, and S charges the largest individual support. The latter
two measures add the inclusive root degree to the logarithm of support size.
-/
noncomputable section
namespace Arbitrary.Sampling
open Balanced (Word)
open Arbitrary.Sparse (selector selector_graph)

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The three comparisons, with one constant uniform in word length, law
and both errors. The middle comparison also holds separately at zero slack. -/
theorem two_way (G : Gadget X Y) (hg : Combinatorial G) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ} (p : Word n → ℝ) (ε η : ℝ), Law p → 0 ≤ ε → ε < 1 →
      0 < η → η < 1 - ε →
      U G p (ε + η) ≤ C * ((Q (lift G p) ε : ℝ) + lg (2/η)) ∧
      Q (lift G p) ε ≤ ⌈max 1 (lg (signTable G).rank) * U G p ε⌉₊ ∧
      (Q (lift G p) (ε+η) : ℝ) ≤ C * (S G p ε + lg (2/η)) := by
  obtain ⟨A,hA,h₁⟩ := protocol_to_joint G hg
  obtain ⟨B,_,h₃⟩ := individual_to_protocol G
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  intro n p ε η hp hε _ hη hl
  have hη' : η ≤ 1 := by linarith
  have hs : 0 ≤ S G p ε := cost_nn G .individual hp hε
  have ht := zero_le_one.trans (lg_slack hη hη')
  exact ⟨(h₁ hp hε hη hη').trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    joint_to_protocol G hp hε,
    (h₃ hp hε hη hη').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hs ht))⟩

/-- The selector has exact simulation coefficient one. -/
theorem selector_two_way :
    ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ} (p : Word n → ℝ) (ε η : ℝ), Law p → 0 ≤ ε → ε < 1 →
      0 < η → η < 1 - ε →
      U selector p (ε+η) ≤ C * ((Q (lift selector p) ε : ℝ) + lg (2/η)) ∧
      Q (lift selector p) ε ≤ ⌈U selector p ε⌉₊ ∧
      (Q (lift selector p) (ε+η) : ℝ) ≤ C * (S selector p ε + lg (2/η)) := by
  obtain ⟨C,hC,h⟩ := two_way selector selector_graph
  refine ⟨C,hC,?_⟩
  intro n p ε η hp hε hu hη hl
  obtain ⟨h₁,h₂,h₃⟩ := h p ε η hp hε hu hη hl
  change Q _ _ ≤ ⌈coefficient selector * U selector p ε⌉₊ at h₂
  rw [selector_coefficient,one_mul] at h₂
  exact ⟨h₁,h₂,h₃⟩

/-- A biased example, with one color having probability 2/5. -/
theorem five_two_way :
    five.freq false = 2/5 ∧
    ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ} (p : Word n → ℝ) (ε η : ℝ), Law p → 0 ≤ ε → ε < 1 →
      0 < η → η < 1 - ε →
      U five p (ε+η) ≤ C * ((Q (lift five p) ε : ℝ) + lg (2/η)) ∧
      Q (lift five p) ε ≤ ⌈max 1 (lg (signTable five).rank) * U five p ε⌉₊ ∧
      (Q (lift five p) (ε+η) : ℝ) ≤ C * (S five p ε + lg (2/η)) :=
  ⟨five_bias,two_way five ((good_iff_combinatorial five).mp five_good)⟩

end Arbitrary.Sampling
