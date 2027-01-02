import Lifting.Arbitrary.PositiveDefs
import Lifting.Balanced.Positive

/-! Positive one-coordinate recovery from a contracting orientation mixture. -/
noncomputable section
namespace Arbitrary.Positive
open Finset Balanced.Positive Balanced.Positive.Config
open scoped BigOperators
set_option linter.concreteInstances false
variable [cfg : Config]

variable {X Y Ω α β : Type} [Fintype X] [Fintype Y] [Fintype Ω]
  [Nonempty X] [Nonempty Y] [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
  {G : Gadget X Y} {w : Ω → ℝ} {κ : ℝ}

/-- The arbitrary-gadget estimate controls every real input, so it
also gives the side estimate restricted to nonnegative inputs. -/
def Side.nonnegative (S : Side X Ω w κ) : Balanced.Positive.Side X Ω w κ :=
  ⟨S.m, S.d, S.dom, fun u a _ => S.energy u a⟩

def sideCost (S : Side X Ω w κ) (u : α → X → ℝ) (i : Ω) :=
  penCost (unif α) (fun x => S.m i (u x)) (fun x => S.d i (u x))

theorem side_bound (S : Side X Ω w κ) (hw : ∀ i, 0 ≤ w i)
    (hκ : 0 ≤ κ) (hκ' : a*κ ≤ 1) (hp : 2-p ≤ e)
    (hn : (2-p)*((Fintype.card X:ℝ)+2) ≤ 1-a*κ)
    (u : α → X → ℝ) (hu : ∀ x i, 0 ≤ u x i) :
    (∑ i, w i * (sideCost S u i)^2) ≤ (whole p u)^2 :=
  Balanced.Positive.side_bound S.nonnegative hw hκ hκ' hp hn u hu

theorem step_fixed (P : Pairing G Ω κ) (hκ : 0 ≤ κ) (hκ' : a*κ ≤ 1) (hp : 2-p ≤ e)
    (hX : (2-p)*((Fintype.card X:ℝ)+2) ≤ 1-a*κ)
    (hY : (2-p)*((Fintype.card Y:ℝ)+2) ≤ 1-a*κ) : Step G gain p := by
  intro α β _ _ _ _ u v hu hv
  obtain ⟨D⟩ := split_mixture P.A.nonnegative P.B.nonnegative P.nn hκ hκ' hp hX hY u v hu hv
  refine ⟨⟨D.I,D.fin,D.a,D.w,D.A,D.B,D.hw,D.hA,D.hB,?_,D.cost⟩⟩
  intro b x y
  exact (P.eq (u x) (v y) b).trans (D.eq b x y)

end Arbitrary.Positive
