/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import Mathlib.Analysis.Matrix.Order

/-!
# Weighted Gram representations for masked Index

The address ranges over `Fin m`. A Boolean mask is held by the address player.
The weight `w` is applied once per character variable on each axis of a Gram matrix.
All energies below are unnormalized sums of squares over matrix entries.
-/

public section

namespace Cslib.Communication.SoS

open Finset Cslib.BitString
open scoped BigOperators

/-- The two evaluation coordinates of a weighted, one-variable Gram matrix. -/
@[expose] noncomputable def coeff (w : ℝ) (s e : Bool) : ℝ :=
  if s then (if e then -1 else 1) / w else 1

/-- A one-coordinate split that does not increase expected squared Frobenius norm. -/
@[expose] def GramSplit (m : ℕ) (w : ℝ) : Prop :=
  ∀ {R : Type} [Fintype R] [DecidableEq R] (Q : (Fin m → Bool) → Matrix R R ℝ),
    (∀ x, (Q x).PosSemidef) →
    ∃ W : Fin m → Matrix (Bool × R) (Bool × R) ℝ,
      (∀ a, (W a).PosSemidef) ∧
      (∀ (a : Fin m) (e : Bool) (i j : R),
        (∑ s : Bool, ∑ t : Bool, coeff w s e * coeff w t e * W a (s, i) (t, j)) =
        𝔼 x, (if x a = e then (2 : ℝ) else 0) * Q x i j) ∧
      (𝔼 a, ∑ i, ∑ j, (W a i j) ^ 2) ≤ 𝔼 x, ∑ i, ∑ j, (Q x i j) ^ 2

/-- The conditional table average, given the bits read by the address vector. -/
@[expose] noncomputable def selected {m n : ℕ} (a : Fin n → Fin m) (u : Fin n → Bool)
    (g : (Fin n → Fin m → Bool) → ℝ) : ℝ :=
  𝔼 x, (∏ l, if x l (a l) = u l then (2 : ℝ) else 0) * g x

/-- Weighted Gram representation of every address-conditioned average of a matrix. -/
@[expose] def GramRep {m n : ℕ} {R : Type} [Fintype R] (w : ℝ)
    (Q : (Fin n → Fin m → Bool) → Matrix R R ℝ)
    (W : (Fin n → Fin m) → Matrix (Finset (Fin n) × R) (Finset (Fin n) × R) ℝ) : Prop :=
  (∀ a, (W a).PosSemidef) ∧
  (∀ (a : Fin n → Fin m) (u : Fin n → Bool) (i j : R),
    (∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
      ((1 / w) ^ S.card * chi ℝ S u) * ((1 / w) ^ T.card * chi ℝ T u) *
        W a (S, i) (T, j)) = selected a u (fun x => Q x i j)) ∧
  (𝔼 a, ∑ i, ∑ j, (W a i j) ^ 2) ≤ 𝔼 x, ∑ i, ∑ j, (Q x i j) ^ 2

end Cslib.Communication.SoS
