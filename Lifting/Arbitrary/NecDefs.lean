import Lifting.Arbitrary.Basic

/-! A common necessary test for recovery. A small random perturbation
of a constant word cannot change the probability of any rectangle much. -/
noncomputable section
open Finset Balanced
open scoped BigOperators
namespace Arbitrary
variable {X Y : Type} [Fintype X] [Fintype Y]

def noiseAt (b : Bool) (t : ℝ) {n : ℕ} (f : Word n → ℝ) : ℝ :=
  𝔼 z, f z * ∏ i, (if z i = b then 2*(1-t) else 2*t)

def Stable (G : Gadget X Y) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ (b : Bool) (n : ℕ)
    (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ),
    (∀ x, u x = 0 ∨ u x = 1) → (∀ y, v y = 0 ∨ v y = 1) →
      |profile G (fun x y => u x * v y) (fun _ => b) -
        noiseAt b t (profile G (fun x y => u x * v y))| ≤ 1/8

end Arbitrary
