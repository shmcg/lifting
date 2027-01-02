import Lifting.Strengthening.FourierUnequal
import Lifting.Strengthening.FourierParity
import Lifting.Strengthening.UniformParity
import Lifting.Arbitrary.Graph

/-! All three bounds in the rectangle obstruction share the same rectangle. -/
noncomputable section
namespace Arbitrary
open Filter Finset
open Balanced (Word fourier)
open Balanced.Swap (DegreeLT)
open Balanced.Positive (Conical)

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Proposition 2.1. DegreeLT (d+1) is degree at most d. The constants
are independent of the input length and the approximant. -/
theorem rectangle_obstruction (G : Gadget X Y) (hG : ¬ Combinatorial G) :
    ∃ U F : ℝ, 0 < U ∧ 0 < F ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ),
      (∀ x, u x = 0 ∨ u x = 1) ∧ (∀ y, v y = 0 ∨ v y = 1) ∧
      let f := profile G (fun x y => u x * v y)
      (∀ (d : ℕ) (q : Word n → ℝ), (∀ z, |f z - q z| ≤ 1/64) →
        (DegreeLT (d+1) q → (n:ℝ) ≤ U * (d:ℝ)^2) ∧
        (Conical d q → (n:ℝ) ≤ U*d)) ∧
      (∀ (d : ℕ) (q : Word n → ℝ), DegreeLT (d+1) q →
        (∑ S, |fourier (fun z => f z - q z) S|) ≤ 1/64 → (n:ℝ) ≤ F*d) := by
  obtain ⟨x,y,_⟩ := G.onto false
  have : Nonempty X := ⟨x⟩
  have : Nonempty Y := ⟨y⟩
  change Fourier.Obstructs G
  by_cases h : Regular G
  · have hc : ¬ ∀ b, Connected G b :=
      fun hc => hG ((good_iff_combinatorial G).mp ⟨h,hc⟩)
    obtain ⟨b,hb⟩ := not_forall.mp hc
    obtain ⟨U,p,hU,hp,hp',hN⟩ := Uniform.disconnected G b hb
    obtain ⟨F,hF,hM⟩ := Fourier.parity b hp hp'
    refine ⟨U,F,hU,hF,?_⟩
    filter_upwards [hN,hM] with n hn hm
    obtain ⟨u,v,a,hu,hv,hard,he⟩ := hn
    exact ⟨u,v,hu,hv,hard,hm _ a he⟩
  · exact Fourier.irregular G h

end Arbitrary
