import Lifting.Analytic.SelectorUpper
import Lifting.Analytic.SelectorLower
import Lifting.Analytic.HCThreshold

/-! The sharp threshold is attained for the color inequality, and excluded
for every expansion with exponential width control. -/
noncomputable section
namespace BaseLimit
open Arbitrary.Sparse (selector selector_graph)
open Real

theorem selector_threshold : threshold selector = 1 + 1 / √2 := by
  have h := threshold_least selector_graph
  have ht := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hq : 1 + 1 / √2 ≤ 2 := by
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg 2]
  exact le_antisymm (h.2 (show 1 + 1 / √2 ∈ {q : ℝ | 1 ≤ q ∧ q ≤ 2 ∧ HC selector q}
    from ⟨le_add_of_nonneg_right (by positivity),hq,selector_upper⟩))
    (selector_lower h.1.1 h.1.2.1 h.1.2.2)

theorem selector_exponent {p : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2) :
    (1 + 1 / √2 < p ↔ ∃ γ, 1 < γ ∧ Indicators selector γ p 1) ∧
    (1 + 1 / √2 < p ↔ ∃ γ C, 1 < γ ∧ 0 < C ∧ Factors selector γ p C) := by
  rw [← selector_threshold]
  exact sharp_exponent selector_graph hp hp'

end BaseLimit
