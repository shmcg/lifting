/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- Adapted for the standalone Lifting package.

public import Lifting.Index.SpacedLevelCount
public import Mathlib.Data.Matrix.Mul
public import Lifting.Index.BalancedCorrelation
import all Lifting.Index.AlternatingTree
import Mathlib.Data.Matrix.Basic

/-!
# A spaced alternating tree for the index gadget

The two players use opposite parities of levels. On a player's side, siblings
at that parity and their parent form a block. Within a block the parent vector
is all ones and the child vectors are unit vectors. A three-bit index and a
balanced table can select a single child uniformly across the opposite block.

## Main results

* `Cslib.Communication.Lifting.Spaced.exists_alternatingTree` constructs the one-coordinate
  matrices used for lifting degree to rank. At every non-root level, multiplication
  entrywise by the gadget moves the matrix from the next level sum to the diagonal
  at this level, in one fixed pair of bases. The construction works over any
  commutative ring, including fields of characteristic two.

This is an original construction for the monotone formula project.
-/

namespace Cslib.Communication.Lifting.Spaced

open Matrix Finset
open Cslib.Communication.Lifting.AlternatingTree

namespace AlternatingTree

variable {H : ℕ}

/-- The root is its own parent by convention. -/
private def parent (v : Vertex H) : Vertex H :=
  if h : level v < H then
    ⟨⟨level v + 1, by omega⟩, ⟨if level v % 4 = 0 then v.2.val / 2 else v.2.val, by
      have hb : v.2.val < 2 ^ (H - (level v + 3) / 4) := v.2.isLt
      change _ < 2 ^ (H - (level v + 1 + 3) / 4)
      split
      · rw [show H - (level v + 3) / 4 = H - (level v + 1 + 3) / 4 + 1 by omega,
          pow_succ] at hb
        omega
      · rwa [show (level v + 1 + 3) / 4 = (level v + 3) / 4 by omega]⟩⟩
  else v

private theorem level_parent {v : Vertex H} (hv : level v < H) :
    level (parent v) = level v + 1 := by
  rw [parent, dite_eq_left hv]
  rfl

private def digit (v : Vertex H) : ℕ := if level v % 4 = 0 then v.2.val % 2 else 0

private theorem eq_of_parent_eq_of_digit_eq {u v : Vertex H}
    (hu : level u < H) (hv : level v < H)
    (hp : parent u = parent v) (hd : digit u = digit v) : u = v := by
  have hq := congrArg (fun x : Vertex H => x.2.val) hp
  rw [parent, dite_eq_left hu, parent, dite_eq_left hv] at hq
  change (if level u % 4 = 0 then u.2.val / 2 else u.2.val) =
    (if level v % 4 = 0 then v.2.val / 2 else v.2.val) at hq
  have eq : u.2.val = v.2.val := by
    have hl := congrArg level hp
    rw [level_parent hu, level_parent hv] at hl
    unfold digit at hd
    split_ifs at hq hd <;> omega
  have hl := congrArg level hp
  rw [level_parent hu, level_parent hv] at hl
  obtain ⟨i, a⟩ := u
  obtain ⟨j, b⟩ := v
  have hij : i = j := Fin.ext (Nat.succ.inj hl)
  subst j
  have hab : a = b := by
    exact Fin.ext eq
  rw [hab]

private def tree : Tree (Vertex H) H where
  level := level
  parent := parent
  digit := digit
  digit_lt v := by unfold digit; split <;> omega
  level_parent := level_parent
  siblings := eq_of_parent_eq_of_digit_eq

/-- A binary sibling block uses 0,1,2 and a unary block uses 3,4.
The last three letters are reserved for balancing. -/
private def address (tag : Bool) (p : Fin 3) : Fin 8 :=
  if tag then (if p = 0 then 3 else 4) else p.castLE (by decide)

private def letters (tag wire active : Bool) : BalancedTable (Fin 8) :=
  if tag then
    if active then ⟨{0,1,2,3}, by decide⟩ else ⟨{3,5,6,7}, by decide⟩
  else if active then
    if wire then ⟨{1,3,4,5}, by decide⟩ else ⟨{0,3,4,5}, by decide⟩
  else if wire then ⟨{1,5,6,7}, by decide⟩ else ⟨{0,5,6,7}, by decide⟩

private theorem lookup : ∀ (a b w c : Bool) (p : Fin 3),
    address a p ∈ (letters b w c).val ↔
      if a = b then p.val = (if b then 0 else if w then 1 else 0) else c = true := by
  decide

private def row (u : Vertex H) : Fin 8 :=
  address (decide (tree.tag 0 u = 1)) ⟨tree.pos 0 u, tree.pos_lt 0 u⟩

private def column (t : Vertex H) : BalancedTable (Fin 8) :=
  letters (decide (tree.tag 1 t = 1)) (decide (tree.wire 1 t = 1)) (decide (tree.pos 1 t = 0))

private def table (t : Vertex H) (i : Fin 8) := decide (i ∈ (column t).val)

private theorem table_row (u t : Vertex H) :
    table t (row u) = true ↔
      if tree.tag 0 u = tree.tag 1 t then tree.pos 0 u = tree.wire 1 t else tree.pos 1 t = 0 := by
  have ha : tree.tag 0 u < 2 := Nat.mod_lt _ (by decide)
  have hb : tree.tag 1 t < 2 := Nat.mod_lt _ (by decide)
  have hw := tree.wire_lt 1 t
  have hz : tree.tag 1 t = 1 → tree.wire 1 t = 0 := by
    intro ht
    simp only [Tree.tag, tree] at ht
    by_cases h : tree.Child 1 t
    · rw [Tree.wire, ite_eq_left h]
      have : level t % 2 = 1 := h.2
      simp only [tree, digit, level_parent h.1]
      split <;> omega
    · rw [Tree.wire, ite_eq_right h]
      simp only [tree, digit]
      split <;> omega
  have he : decide (tree.tag 0 u = 1) = decide (tree.tag 1 t = 1) ↔ tree.tag 0 u = tree.tag 1 t := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    omega
  simp only [table, row, column, decide_eq_true_eq, lookup, he]
  split_ifs <;> omega

private theorem selects : tree.Selects (fun u t : Vertex H => table t (row u)) := by
  intro s u t v hv h₁ h₂
  have hs : level v % 2 = s := hv.2
  obtain ⟨htag, hpos⟩ := tree.select hv h₁ h₂
  change (if s = 0 then table t (row u) else table u (row t)) = true ↔ u = v
  rcases show s = 0 ∨ s = 1 by omega with rfl | rfl
  · rw [ite_eq_left rfl, table_row, ite_eq_left (htag.mpr rfl)]
    exact hpos
  · have hne : tree.tag 0 t ≠ tree.tag 1 u := Ne.symm (mt htag.mp (by decide))
    have hw : tree.wire 0 t = 0 := by
      rcases h₂ with rfl | ⟨h, rfl⟩
      · rw [Tree.wire, ite_eq_right (by simp only [Tree.Child, tree]; omega)]
        simp only [tree, digit]
        split <;> omega
      · rw [Tree.wire, ite_eq_left h]
        simp only [tree, digit]
        change level (parent t) % 2 = 1 at hs
        rw [level_parent h.1] at hs ⊢
        split <;> omega
    rw [ite_eq_right (by decide), table_row, ite_eq_right hne, ← hw]
    exact hpos

end AlternatingTree

open AlternatingTree

/-- In one common pair of bases, the `j`-th matrix is supported at level sum
`2*j+1`, but masking it by the index gadget gives the diagonal projector at level `j`.
Physical rows and columns can repeat gadget letters. In particular the alphabet
does not grow with the height `H` of the tree. -/
public theorem exists_alternatingTree (F : Type*) [CommRing F] (H : ℕ) :
    ∃ (x : Vertex H → Fin 8) (y : Vertex H → BalancedTable (Fin 8))
      (L R : Matrix (Vertex H) (Vertex H) F)
      (W : ℕ → Matrix (Vertex H) (Vertex H) F)
      (L' R' : Matrix (Vertex H) (Vertex H) F),
      L' * L = 1 ∧ R * R' = 1 ∧
      (∀ j, j < H → ∀ a b,
        (L * (Matrix.of fun s t => if decide (x s ∈ (y t).val) then W j s t else 0) * R) a b =
          if a = b ∧ level a = j then 1 else 0) ∧
      (∀ j, j < H → ∀ a b, level a + level b ≠ 2 * j + 1 → (L * W j * R) a b = 0) := by
  exact ⟨row, column, tree.matrices F selects⟩

end Cslib.Communication.Lifting.Spaced
