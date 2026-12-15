/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lifting.Index.BalancedCorrelation
public import CslibFrontier.Computability.Communication.Operations
import Mathlib.Logic.Equiv.Basic

/-!
# Embedding intersections in balanced Index

Use four addresses labelled by two bits. The table with parameters `b,v`
returns `u xor v xor (a and b)` at address `a,u`. Duplicate both copies
to get eight addresses. Three independent public bits per position hide
the local inputs, leaving a law that depends only on the resulting word.
-/

public section

namespace Cslib.Communication.Lifting.Lines

open Finset

abbrev Seed (ι : Type) := ι → Bool × Bool × Bool

private def address (a u : Bool) : Fin 8 :=
  if a then (if u then 3 else 2) else (if u then 1 else 0)

private def table (b v : Bool) : BalancedTable (Fin 8) :=
  if b then
    if v then ⟨{0,3,4,7}, by decide⟩ else ⟨{1,2,5,6}, by decide⟩
  else
    if v then ⟨{0,2,4,6}, by decide⟩ else ⟨{1,3,5,7}, by decide⟩

private theorem lookup (a u b v : Bool) :
    decide (address a u ∈ (table b v).val) = (u ^^ v ^^ (a && b)) := by
  revert a u b v
  decide

variable {ι Z : Type}

/-- A fixed distribution of physical input pairs for each logical word. -/
def onFiber (q : Protocol (ι → Fin 8) (ι → BalancedTable (Fin 8)) Z)
    (z : ι → Bool) (w : Seed ι) : Z :=
  q.run (fun e => address (w e).1 (w e).2.2)
        (fun e => table (w e).2.1 (z e ^^ (w e).2.2 ^^ ((w e).1 && (w e).2.1)))

theorem fiber_valid (r : (ι → Bool) → Z → Prop)
    (q : Protocol (ι → Fin 8) (ι → BalancedTable (Fin 8)) Z)
    (hq : ∀ x y, r (fun e => decide (x e ∈ (y e).val)) (q.run x y))
    (z : ι → Bool) (w : Seed ι) : r z (onFiber q z w) := by
  unfold onFiber
  convert hq _ _ using 1
  funext e
  rw [lookup]
  generalize z e = a
  obtain ⟨b,c,d⟩ := w e
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private def scramble (a b : Bool) : Equiv.Perm (Bool × Bool × Bool) where
  toFun w := (w.1 ^^ a, w.2.1 ^^ b, w.2.2 ^^ (w.2.1 && a))
  invFun w := (w.1 ^^ a, w.2.1 ^^ b, w.2.2 ^^ ((w.2.1 ^^ b) && a))
  left_inv := by revert a b; decide
  right_inv := by revert a b; decide

private theorem scramble_table (a b z : Bool) (w : Bool × Bool × Bool) :
    let w' := scramble a b w
    (z ^^ w.2.2 ^^ (w.1 && b) ^^ (w.1 && w.2.1)) =
      (z ^^ (a && b) ^^ w'.2.2 ^^ (w'.1 && w'.2.1)) := by
  revert a b z w
  decide

/-- The random change of variables in the coupling is a permutation. -/
def reindex (x y : ι → Bool) : Equiv.Perm (Seed ι) :=
  Equiv.piCongrRight (fun i => scramble (x i) (y i))

/-- Fixing the public seed, the two input maps depend only on local bits. -/
def embed (q : Protocol (ι → Fin 8) (ι → BalancedTable (Fin 8)) Z)
    (z : ι → Bool) (w : Seed ι) : Protocol (ι → Bool) (ι → Bool) Z :=
  q.comap
    (fun x e => address ((w e).1 ^^ x e) ((w e).2.2 ^^ ((w e).2.1 && x e)))
    (fun y e => table ((w e).2.1 ^^ y e)
      (z e ^^ (w e).2.2 ^^ ((w e).1 && y e) ^^ ((w e).1 && (w e).2.1)))

@[simp] theorem embed_depth
    (q : Protocol (ι → Fin 8) (ι → BalancedTable (Fin 8)) Z)
    (z : ι → Bool) (w : Seed ι) : (embed q z w).depth = q.depth := by
  simp only [embed, Protocol.depth_comap]

theorem embed_run (q : Protocol (ι → Fin 8) (ι → BalancedTable (Fin 8)) Z)
    (z : ι → Bool) (w : Seed ι) (x y : ι → Bool) :
    (embed q z w).run x y =
      onFiber q (fun e => z e ^^ (x e && y e)) (reindex x y w) := by
  rw [embed, Protocol.run_comap, onFiber]
  apply congrArg (q.run _)
  funext i
  exact congrArg (table ((w i).2.1 ^^ y i)) (scramble_table (x i) (y i) (z i) (w i))

end Cslib.Communication.Lifting.Lines
