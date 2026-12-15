/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

/-!
# Routing holes in a permutation through a butterfly

A nonzero destination i receives one unit of flow from perm i. The unused source
perm 0 is the only unmatched vertex. At each level a path is given a lane
(color). We will count proposals to connect the unused source to a destination.
-/
@[expose] public section

namespace Cslib.Communication.Lifting.Lines.Host

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Paint (n : ℕ) := Fin n → Fin (8 * n + 1)

structure State (n : ℕ) where
  perm : Equiv.Perm (Word n)
  color : Word n → Paint n

def zero (n : ℕ) : Word n := fun _ => false

variable {n : ℕ}

def weave (t : ℕ) (i b : Word n) : Word n := fun k => if k.val < t then i k else b k

def spot (x : State n) (i : Word n) (t : Fin n) :=
  (weave t.val i (x.perm i), x.color i t)

def Safe (x : State n) : Prop :=
  ∀ i j, i ≠ zero n → j ≠ zero n → ∀ t : Fin n, spot x i t = spot x j t → i = j

def Available (x : State n) (u : Word n × Paint n) : Prop :=
  ∀ j, j ≠ zero n → ∀ t : Fin n, (weave t.val u.1 (x.perm (zero n)), u.2 t) ≠ spot x j t

end Cslib.Communication.Lifting.Lines.Host
