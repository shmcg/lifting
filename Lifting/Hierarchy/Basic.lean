/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Alternating rectangle formulas

The cost is the maximum log fan-in. A positive level starts with OR.
Each subsequent gate is written as the negation of another OR, giving the
dual leaf convention by De Morgan. Repeating children pads smaller fan-ins.
-/

@[expose] public section

namespace Cslib.Communication.Hierarchy

variable {X Y : Type}

/-- Leave a rectangle unchanged at the bottom, complement a lower-level formula otherwise. -/
def branch (k : ℕ) (p : Prop) : Prop := if k = 0 then p else ¬ p

/-- Depth `k`, top OR, fan-in at most `2 ^ t`. Depth zero is a rectangle. -/
def S : ℕ → ℕ → (X → Y → Prop) → Prop
  | 0, _, f => ∃ a : X → Prop, ∃ b : Y → Prop, ∀ x y, f x y ↔ a x ∧ b y
  | k + 1, t, f => ∃ g : Fin (2 ^ t) → X → Y → Prop,
      (∀ i, S k t (g i)) ∧ ∀ x y, f x y ↔ ∃ i, branch k (g i x y)

/-- The dual class uses a top AND and the dual leaf convention. -/
def P (k t : ℕ) (f : X → Y → Prop) : Prop := S k t (fun x y => ¬ f x y)

abbrev Word (m : ℕ) := Fin m → Bool

/-- Inner product modulo two as a binary predicate. -/
def ip (m : ℕ) (x y : Word m) : Prop := (∑ i, x i * y i) = true

/-- Sign matrix of a predicate. -/
noncomputable def sign (f : X → Y → Prop) : Matrix X Y (ZMod 3) := by
  classical
  exact Matrix.of fun x y => if f x y then -1 else 1

/-- Number of erroneous entries. -/
noncomputable def errors [Fintype X] [Fintype Y] (A B : Matrix X Y (ZMod 3)) : ℕ :=
  (Finset.univ.filter fun p : X × Y => A p.1 p.2 ≠ B p.1 p.2).card

/-- The quantitative form of Walsh rigidity needed for the hierarchy transfer. -/
def WalshRigidity : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, 16 ≤ m → ∀ (B : Matrix (Word m) (Word m) (ZMod 3)) (r : ℕ),
    2 ^ 32 * errors (sign (ip m)) B ≤ Fintype.card (Word m × Word m) →
    B.rank ≤ 2 ^ r → m ≤ C * (r + 1) ^ 2

end Cslib.Communication.Hierarchy
