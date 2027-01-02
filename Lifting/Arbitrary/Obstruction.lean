import Lifting.Arbitrary.Recovery

/-! The contrapositive gives a single rectangle at each cutoff that defeats
every low-degree approximant. AND and XOR fail different graph conditions. -/
noncomputable section
namespace Arbitrary
open Balanced (Word)
open Balanced.Swap (DegreeLT)
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem obstruction (G : Gadget X Y) (h : ¬ Combinatorial G) (d : ℕ) :
    ∃ (n : ℕ) (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ),
      (∀ x, u x = 0 ∨ u x = 1) ∧ (∀ y, v y = 0 ∨ v y = 1) ∧
      ∀ q : Word n → ℝ, DegreeLT d q →
        ∃ z, 1/64 < |profile G (fun x y => u x * v y) z - q z| := by
  obtain ⟨x,y,_⟩ := G.onto false
  let : Nonempty X := ⟨x⟩
  let : Nonempty Y := ⟨y⟩
  have he := mt (low_iff G).mp h
  unfold Low at he
  push Not at he
  exact he d

def andG : Gadget Bool Bool := ⟨fun x y => x && y, by decide⟩
def xorG : Gadget Bool Bool := ⟨fun x y => x ^^ y, by decide⟩

theorem and_fails : ¬ Combinatorial andG := by
  intro h
  have he := (h true).1.1 false true
  exact (by decide : andG.rowDegree true false ≠ andG.rowDegree true true) he

theorem xor_fails : ¬ Combinatorial xorG := by
  intro h
  have hc := ((good_iff_combinatorial xorG).mpr h).2 false
  let f := fun b : Bool => if b then (1:ℝ) else 0
  have he := hc f f (by intro x y; cases x <;> cases y <;> simp [xorG]) false true
  simp [f] at he

end Arbitrary
