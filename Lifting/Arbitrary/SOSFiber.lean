import Lifting.Balanced.SOSFiber
import Lifting.Arbitrary.Channel

/-! Biregularity supplies exactly the uniform marginals used by swap transfer. -/
namespace Arbitrary.Transfer
export Balanced.Swap (first density kernel density_invariant kernel_nonneg density_eq
  density_nonneg smooth smooth_eq pairEquiv pair_mean kernel_marginal weighted_marginal)

open Finset
open Balanced (fourier)
open Balanced.Swap (Pairs corr energy)
open scoped BigOperators
variable {n : ℕ} {X Y I : Type} [Fintype X] [Fintype Y] [Nonempty Y] [Fintype I]

theorem profile_eq (G : Gadget X Y) [Regular G] (A : (Fin n → X) → I → ℝ) (B : (Fin n → Y) → I → ℝ) :
    profile G (fun x y => ∑ i, A x i * B y i) =
      corr (density G) (smooth G A) (fun w => B (first w)) :=
  Balanced.Swap.pairProfile_eq G A B

theorem profile_transfer [Nonempty X] (G : Gadget X Y) [Regular G] (A : (Fin n → X) → I → ℝ)
    (B : (Fin n → Y) → I → ℝ) (P : Pairs n Y → I → ℝ) :
    (∑ s, |fourier (fun z => profile G (fun x y => ∑ i, A x i * B y i) z -
      corr (density G) P (fun w => B (first w)) z) s|)^2 ≤
      energy (density G) (fun w i => smooth G A w i - P w i) *
        (𝔼 y, ∑ i, B y i ^ 2) :=
  Balanced.Swap.pairProfile_transfer G A B P

end Arbitrary.Transfer
