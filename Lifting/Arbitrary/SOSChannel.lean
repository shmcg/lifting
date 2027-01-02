import Lifting.Balanced.SOSChannel
import Lifting.Arbitrary.Channel

/-! The paired posterior for arbitrary gadgets uses the contraction of the two color graphs. -/
noncomputable section
namespace Arbitrary.Gadget
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y]

def unif (α : Type) [Fintype α] : ℝ := (Fintype.card α : ℝ)⁻¹

lemma unif_mean (u : X → ℝ) : (∑ x, unif X * u x) = 𝔼 x, u x :=
  Balanced.Gadget.unif_mean u

lemma unif_word {n : ℕ} : (∏ _i : Fin n, unif X) = unif (Fin n → X) :=
  Balanced.Gadget.unif_word

variable (G : Gadget X Y)

def posterior (w : Y × Y) (x : X) : ℝ := Balanced.Swap.posterior G w x
def obs (w : Y × Y) : ℝ := Balanced.Swap.obs G w

lemma post_nn (w : Y × Y) (x : X) : 0 ≤ G.posterior w x :=
  Balanced.Swap.post_nn G w x

lemma post_sum [Nonempty X] (w : Y × Y) : ∑ x, G.posterior w x = 1 :=
  Balanced.Swap.post_sum G w

lemma post_mul (w : Y × Y) (x : X) :
    G.mass w * G.posterior w x = unif X * G.kernel x w :=
  Balanced.Swap.post_mul G w x

lemma post_mean (w : Y × Y) (f : X → ℝ) :
    G.mass w * (∑ x, G.posterior w x * f x) = 𝔼 x, G.kernel x w * f x :=
  Balanced.Swap.post_mean G w f

lemma post_marginal [Regular G] [Nonempty Y] (f : X → ℝ) :
    (∑ w, G.obs w * ∑ x, G.posterior w x * f x) = ∑ x, unif X * f x :=
  Balanced.Swap.post_marginal G f

lemma post_sq (w : Y × Y) (f : X → ℝ) :
    G.mass w * (∑ x, G.posterior w x * f x)^2 = G.mass w * (G.cond f w)^2 :=
  Balanced.Swap.post_sq G w f

variable [Nonempty X] [Nonempty Y] [Regular G]

@[instance_reducible] def pairedSystem {k : ℝ} (hk : 0 < k) (hk' : k < 1)
    (hs : ∀ u, (𝔼 w, G.mass w * (G.cond u w)^2) ≤ (𝔼 x, u x)^2 + k * Balanced.variance u) : SmoothLift.System :=
  Balanced.Swap.systemOfContraction G hk hk' hs

end Arbitrary.Gadget
