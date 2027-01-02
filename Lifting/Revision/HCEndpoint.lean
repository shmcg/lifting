import Lifting.Revision.HCExact
import Lifting.Revision.Mixed
import Lifting.Analytic.Selector

/-!
# Sharp exponent with unit prefactor (Theorem 5.7)

The same strict threshold governs arbitrary finite rectangle prefactors,
unit cost on all nonnegative products, and unit cost on finite nonnegative
factorizations. This includes the upper endpoint p = 2.
-/
noncomputable section
namespace BaseLimit
open Real Arbitrary Arbitrary.Nec Balanced.Positive
open Arbitrary.Sparse (selector selector_graph)

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  {G : Gadget X Y} {p : ℝ}

theorem sharp_exponent_one (hg : Combinatorial G) (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    (threshold G < p ↔ ∃ γ C, 1 < γ ∧ Indicators G γ p C) ∧
    (threshold G < p ↔ ∃ γ, 1 < γ ∧ Factors G γ p 1) ∧
    (threshold G < p ↔ ∃ γ, 1 < γ ∧ PositiveRecovery G γ p) := by
  have prod : threshold G < p ↔ ∃ γ, 1 < γ ∧ Factors G γ p 1 := by
    constructor
    · intro h
      exact UnitCost.sharp_of_mixed hg h hp2 (mixed_hc hg h hp2)
    · rintro ⟨γ,hγ,H⟩
      exact threshold_lt_of_indicators (factors_indicators H) hγ hp hp2 zero_le_one
  refine ⟨⟨?_,?_⟩,prod,⟨?_,?_⟩⟩
  · intro h
    obtain ⟨γ,hγ,H⟩ := prod.mp h
    exact ⟨γ,1,hγ,factors_indicators H⟩
  · rintro ⟨γ,C,hγ,H⟩
    apply threshold_lt_of_indicators _ hγ hp hp2 (abs_nonneg C)
    intro n u v hu hv
    exact UnitCost.weaken (H n u v hu hv)
      (mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg (np_nn _ _) (np_nn _ _)))
  · intro h
    obtain ⟨γ,hγ,H⟩ := prod.mp h
    exact ⟨γ,hγ,factors_positive H⟩
  · rintro ⟨γ,hγ,H⟩
    exact prod.mpr ⟨γ,hγ,positive_factors H⟩

/-- At p = 2, the graph criterion alone suffices. -/
theorem positive_recovery_two (hg : Combinatorial G) :
    ∃ γ, 1 < γ ∧ PositiveRecovery G γ 2 := by
  obtain ⟨r,γ,hr,hr2,hγ,H⟩ := (positive_iff G).mpr hg
  have ht := threshold_lt_of_indicators (factors_indicators (positive_factors H))
    hγ hr.le hr2.le zero_le_one
  exact (sharp_exponent_one hg (by norm_num : (1 : ℝ) ≤ 2) le_rfl).2.2.mp (ht.trans hr2)

theorem selector_exponent_one (hp : 1 ≤ p) (hp2 : p ≤ 2) :
    (1 + 1 / √2 < p ↔ ∃ γ C, 1 < γ ∧ Indicators selector γ p C) ∧
    (1 + 1 / √2 < p ↔ ∃ γ, 1 < γ ∧ Factors selector γ p 1) ∧
    (1 + 1 / √2 < p ↔ ∃ γ, 1 < γ ∧ PositiveRecovery selector γ p) := by
  rw [← selector_threshold]
  exact sharp_exponent_one selector_graph hp hp2

end BaseLimit
