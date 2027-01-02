import Lifting.Analytic.InfoHist
import Lifting.Analytic.InfoLimit

/-! The information bound for the mean width of a transcript profile.
All expansions here agree with the profile on *every* word. Only the
objective (average width of active subcubes) depends on the fixed word. -/
noncomputable section
namespace Pointwise
open Balanced (Word)
open Balanced.Positive Arbitrary Real Finset
open scoped Classical BigOperators
variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ}

/-- The information cost in this statement is in nats, weighted by the
probability of this transcript. We do not assume the transcript occurs
on the reference fiber. The proof only uses positive recovery on rectangles. -/
theorem meanWidth [Nonempty X] [Nonempty Y] {G : Gadget X Y} {γ p : ℝ}
    (hg : 1 < γ) (hp : 1 < p) (hp2 : p ≤ 2) (hr : PositiveRecovery G γ p) :
    HasMeanWidth G γ := by
  intro n z u v hu hv
  let M := fun x y => u x * v y
  have hm (x y) : 0 ≤ M x y := mul_nonneg (hu _) (hv _)
  obtain ⟨E⟩ := one_factor hr u v hu hv
  obtain ⟨c,hc,ho⟩ := optimal z (representable E)
  refine ⟨c,hc.1,hc.2,?_⟩
  change 2 * log γ * price z c ≤ internal G z M
  rcases (profile_nn G z M hm).eq_or_lt with he|hz
  · obtain ⟨h₁,h₂⟩ := on_null G z M hm he.symm hc
    rw [h₁,h₂,mul_zero]
  · exact remove_penalty _ ((Fintype.card (Fin n → X) : ℝ) + Fintype.card (Fin n → Y))
      _ _ _ hz (hist_bound hg hp hp2 hr z u v hu hv hz ho)

end Pointwise
