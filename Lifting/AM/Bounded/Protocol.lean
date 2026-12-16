/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Transfer
public import Lifting.AM.UAM.Tree

@[expose] public section
noncomputable section
namespace UAM.Bounded
open scoped Classical

variable {n : ℕ} {Z : Type} [Fintype Z]

def StepStable (P : W n → W n → W n → W n → Z → ℝ) (B : ℝ) : Prop :=
  ∀ x y, ∃ G : W n → Fin n → ℝ, (∀ d t, 0 ≤ G d t) ∧
    (∀ d, ∑ t, G d t ≤ B) ∧ ∀ d t,
      (∑ z, tri (P d d x y z) (P (flip d t) (flip d t) x y z)) ≤ G d t + G (flip d t) t

def Stable (P : W n → W n → W n → W n → Z → ℝ) (B : ℝ) : Prop :=
  ∀ x y, ∃ G : W n → Fin n → ℝ, (∀ d t, 0 ≤ G d t) ∧
    (∀ d, ∑ t, G d t ≤ B) ∧ ∀ d t (p q : ℝ), 0 ≤ p → 0 ≤ q →
      (∑ z, tri (p * P d d x y z) (q * P (flip d t) (flip d t) x y z)) ≤
       tri p q + p * G d t + q * G (flip d t) t

structure Spec (H : W n → W n → W n → Prop) (R : W n → W n → Prop) (ε B L : ℝ)
    (P : W n → W n → W n → W n → Z → ℝ) (e : Z → Bool) : Prop where
  nonneg : ∀ d d' x y z, 0 ≤ P d d' x y z
  total : ∀ d d' x y, ∑ z, P d d' x y z = 1
  factor : ∃ l r : W n → W n → Z → ℝ, ∀ d d' x y z, P d d' x y z = l d x z * r d' y z
  stable : Stable P B
  size : Real.log (Fintype.card Z) ≤ L
  sound : ∀ d d' x y z, ¬ R x y → e z = true → P d d' x y z = 0
  complete : ∀ d x y, H d x y → (∑ z, if e z then 0 else P d d x y z) ≤ ε

def Solves (H : W n → W n → W n → Prop) (R : W n → W n → Prop) (ε B L : ℝ) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (_ : Nonempty Z)
    (P : W n → W n → W n → W n → Z → ℝ) (e : Z → Bool), Spec H R ε B L P e

end UAM.Bounded
