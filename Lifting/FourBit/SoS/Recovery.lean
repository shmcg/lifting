module

public import Lifting.FourBit.SoS.Degree
public import Lifting.FourBit.Gadget
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.Order.BigOperators.Expect

/-! # Root degree, sums of squares and approximate PSD factorizations -/

@[expose] public section

noncomputable section
open scoped BigOperators
open Matrix Finset
namespace SOSLift
open Gadget
variable {ι J : Type} {d : ℕ}
abbrev Word (ι : Type) := ι → Bool
abbrev Addr (ι : Type) := ι → Fin 4
abbrev Col (ι : Type) := ι → Fin 4
abbrev Mat (R : Type) := Matrix R R ℝ

inductive SOS (d : ℕ) : (Word ι → ℝ) → Prop
  | zero : SOS d (fun _ => 0)
  | square {f : Word ι → ℝ} (h : DegreeLT d f) : SOS d (fun x => f x ^ 2)
  | add {f g : Word ι → ℝ} (hf : SOS d f) (hg : SOS d g) :
      SOS d (fun x => f x + g x)
  | scale {f : Word ι → ℝ} {a : ℝ} (h : 0 ≤ a) (hf : SOS d f) :
      SOS d (fun x => a * f x)

lemma SOS.sum {f : J → Word ι → ℝ} (s : Finset J) (h : ∀ j, SOS d (f j)) :
    SOS d (fun z => ∑ j ∈ s, f j z) :=
  sum_closed _ .zero (fun _ _ => SOS.add) s f h

lemma SOS.avg [Fintype J] {f : J → Word ι → ℝ} (h : ∀ j, SOS d (f j)) :
    SOS d (fun z => 𝔼 j, f j z) := by
  simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  exact .scale (by positivity) (.sum univ h)

def Separated (d : ℕ) (f : Word ι → ℝ) (δ : ℝ) : Prop :=
  ∀ g, SOS d g → ∀ ε, (∀ z, |g z - f z| ≤ ε) → δ ≤ ε

def ApproxPSD (r : ℕ) (f : Word ι → ℝ) (ξ : ℝ) : Prop :=
  ∃ (A : Addr ι → Mat (Fin r)) (B : Col ι → Mat (Fin r)),
    (∀ x, (A x).PosSemidef) ∧ (∀ b, (B b).PosSemidef) ∧
    ∀ x b, |(A x * B b).trace - f (word x b)| ≤ ξ

end SOSLift
