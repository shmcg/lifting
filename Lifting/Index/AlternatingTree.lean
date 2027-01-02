/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- Adapted for the standalone Lifting package.

public import Lifting.Index.LevelCount
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic

/-!
# A binary alternating tree for the index gadget

The two players use opposite parities of levels. On a player's side, siblings
at that parity and their parent form a block. Within a block the parent vector
is all ones and the child vectors are unit vectors. A four-bit index and a
Boolean table can select a single child uniformly across the opposite block.

## Main results

* `Cslib.Communication.Lifting.exists_alternatingTree` constructs the one-coordinate
  matrices used for lifting degree to rank. At every non-root level, multiplication
  entrywise by the gadget moves the matrix from the next level sum to the diagonal
  at this level, in one fixed pair of bases. The construction works over any
  commutative ring, including fields of characteristic two.

This is an original construction for the monotone formula project.
-/

namespace Cslib.Communication.Lifting

open Matrix Finset

namespace AlternatingTree

variable {H : ℕ}

/-- The algebraic construction needs a parent one level higher and a bit
distinguishing siblings. A parent may have just one child. -/
private structure Tree (V : Type) (H : ℕ) where
  level : V → ℕ
  parent : V → V
  digit : V → ℕ
  digit_lt : ∀ v, digit v < 2
  level_parent : ∀ {v}, level v < H → level (parent v) = level v + 1
  siblings : ∀ {u v}, level u < H → level v < H →
    parent u = parent v → digit u = digit v → u = v

namespace Tree

variable {V : Type} (T : Tree V H)

/-- Side zero groups even-level children. Side one groups odd-level children. -/
private abbrev Child (s : ℕ) (v : V) : Prop :=
  T.level v < H ∧ T.level v % 2 = s

/-- Physical positions covered by the column indexed by `v` on side `s`. -/
private abbrev Covers (s : ℕ) (v u : V) : Prop :=
  u = v ∨ T.Child s u ∧ T.parent u = v

private def tag (s : ℕ) (u : V) : ℕ := (T.level u + s) / 2 % 2

private def pos (s : ℕ) (u : V) : ℕ :=
  if T.Child s u then T.digit u else 2

private def wire (s : ℕ) (u : V) : ℕ :=
  T.digit (if T.Child s u then T.parent u else u)

private theorem pos_lt (s : ℕ) (u : V) : T.pos s u < 3 := by
  unfold pos
  have := T.digit_lt u
  split <;> omega

private theorem wire_lt (s : ℕ) (u : V) : T.wire s u < 2 := T.digit_lt _

private theorem select {s : ℕ} {u t v : V}
    (hv : T.Child s v) (hu : T.Covers s (T.parent v) u) (ht : T.Covers (1 - s) v t) :
    (T.tag s u = T.tag (1 - s) t ↔ s = 0) ∧ (T.pos s u = T.wire (1 - s) t ↔ u = v) := by
  have hu' : T.level u = T.level v + 1 ∨ T.level u = T.level v := by
    rcases hu with rfl | ⟨h, e⟩
    · exact Or.inl (T.level_parent hv.1)
    · have h' := congrArg T.level e
      rw [T.level_parent h.1, T.level_parent hv.1] at h'
      omega
  have ht' : T.level t = T.level v ∨ T.level t + 1 = T.level v := by
    rcases ht with rfl | ⟨h, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (T.level_parent h.1).symm
  have hs := hv.2
  refine ⟨by unfold tag; omega, ?_⟩
  have hw : T.wire (1 - s) t = T.digit v := by
    rcases ht with rfl | ⟨h, rfl⟩
    · rw [wire, ite_eq_right (by unfold Child; omega)]
    · rw [wire, ite_eq_left h]
  rw [hw]
  constructor
  · intro h
    rw [pos] at h
    split at h
    · rename_i hchild
      apply T.siblings hchild.1 hv.1 _ h
      exact hu.elim (fun e => by
        have hl := congrArg T.level e
        rw [T.level_parent hv.1] at hl
        have := hchild.2
        omega) And.right
    · have := T.digit_lt v
      omega
  · rintro rfl
    rw [pos, ite_eq_left hv]

/-- A local gadget isolates the designated child in each alternating block. -/
private def Selects (G : V → V → Bool) : Prop :=
  ∀ {s u t v}, T.Child s v → T.Covers s (T.parent v) u → T.Covers (1 - s) v t →
    ((if s = 0 then G u t else G t u) = true ↔ u = v)

variable {G : V → V → Bool}

private theorem selected (hg : T.Selects G) {s : ℕ} {u t v : V} (hv : T.Child s v) :
    ((if s = 0 then G u t else G t u) = true ∧
      T.Covers s (T.parent v) u ∧ T.Covers (1 - s) v t) ↔
      T.Covers s v u ∧ T.Covers (1 - s) v t := by
  constructor
  · rintro ⟨ht, h₁, h₂⟩
    exact ⟨Or.inl ((hg hv h₁ h₂).mp ht), h₂⟩
  · rintro ⟨hu, h₂⟩
    have he : u = v := by
      rcases hu with h | ⟨h, e⟩
      · exact h
      · have hl := congrArg T.level e
        rw [T.level_parent h.1] at hl
        have := h.2
        have := hv.2
        omega
    have h₁ : T.Covers s (T.parent v) u := by rw [he]; exact Or.inr ⟨hv, rfl⟩
    exact ⟨(hg hv h₁ h₂).mpr he, h₁, h₂⟩

private def left (v : V) := if T.level v % 2 = 0 then T.parent v else v
private def right (v : V) := if T.level v % 2 = 0 then v else T.parent v

private theorem selected_iff (hg : T.Selects G) {v : V} (hv : T.level v < H) (u t : V) :
    (G u t = true ∧ T.Covers 0 (T.left v) u ∧ T.Covers 1 (T.right v) t) ↔
      T.Covers 0 v u ∧ T.Covers 1 v t := by
  unfold left right
  split
  · next h => exact T.selected hg ⟨hv, h⟩
  · next h =>
    have hv' : T.Child 1 v := ⟨hv, by omega⟩
    have hg : (G u t = true ∧ T.Covers 1 (T.parent v) t ∧ T.Covers 0 v u) ↔
        T.Covers 1 v t ∧ T.Covers 0 v u := T.selected hg hv'
    rw [@and_comm (T.Covers 0 v u) (T.Covers 1 (T.parent v) t), hg, and_comm]

variable [Fintype V] [DecidableEq V] (F : Type*) [CommRing F]

/-- Incidences of the children and their parents on one side. -/
private def edges (s : ℕ) : Matrix V V F :=
  of fun i j => if T.Child s i ∧ T.parent i = j then 1 else 0

private theorem edges_sq (s : ℕ) :
    (T.edges F s : Matrix V V F) * T.edges F s = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  simp only [edges, Matrix.of_apply]
  split
  · next h =>
    have hl := congrArg T.level h.2
    rw [T.level_parent h.1.1] at hl
    have := h.1.2
    rw [ite_eq_right (by unfold Child; omega), mul_zero]
  · exact zero_mul _

private theorem basis_inv (s : ℕ) :
    (1 + T.edges F s : Matrix V V F) * (1 - T.edges F s) = 1 := by
  rw [add_mul, one_mul, mul_sub, mul_one, edges_sq]
  simp

private theorem inv_basis (s : ℕ) :
    (1 - T.edges F s : Matrix V V F) * (1 + T.edges F s) = 1 := by
  rw [sub_mul, one_mul, mul_add, mul_one, edges_sq]
  simp

omit [Fintype V] in
private theorem basis_entry (s : ℕ) (v u : V) :
    ((1 + T.edges F s).col v) u = if T.Covers s v u then 1 else (0 : F) := by
  change (1 + T.edges F s) u v = _
  rw [Matrix.add_apply, Matrix.one_apply, edges, Matrix.of_apply]
  by_cases hu : u = v
  · subst u
    have h : ¬ (T.Child s v ∧ T.parent v = v) := by
      intro he
      have hl := congrArg T.level he.2
      rw [T.level_parent he.1.1] at hl
      omega
    rw [ite_eq_right h, ite_eq_left rfl, ite_eq_left (Or.inl rfl), add_zero]
  · simp [Covers, hu]

private def term (u t : V) : Matrix V V F :=
  vecMulVec ((1 + T.edges F 0).col u) ((1 + T.edges F 1).col t)

omit [Fintype V] in
private theorem term_entry (v w u t : V) :
    T.term F v w u t = if T.Covers 0 v u ∧ T.Covers 1 w t then 1 else 0 := by
  rw [term, vecMulVec_apply, basis_entry, basis_entry]
  split_ifs <;> simp_all

private theorem term_transform (u t a b : V) :
    ((1 - T.edges F 0) * T.term F u t * (1 - T.edges F 1)ᵀ : Matrix V V F) a b =
      if a = u ∧ b = t then 1 else 0 := by
  rw [term, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, ← col_mul_eq_mulVec_col,
    ← col_mul_eq_mulVec_col, inv_basis, inv_basis, vecMulVec_apply]
  change (1 : Matrix V V F) a u * (1 : Matrix V V F) b t = _
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp_all

private def witness (j : ℕ) : Matrix V V F :=
  ∑ v : V with T.level v = j, T.term F (T.left v) (T.right v)

private theorem witness_gadget (hg : T.Selects G) {j : ℕ} (hj : j < H) :
    (Matrix.of fun u t : V => if G u t then T.witness F j u t else 0) =
      ∑ v : V with T.level v = j, T.term F v v := by
  ext u t
  rw [Matrix.of_apply, witness, Matrix.sum_apply, Matrix.sum_apply, Finset.ite_sum_zero]
  apply Finset.sum_congr rfl
  intro v hv
  have hv' : T.level v < H := (mem_filter.mp hv).2 ▸ hj
  simp only [term_entry, ← ite_and, T.selected_iff hg hv']

/-- Every selecting mask gives the same two basis changes, independently
of the tree's branching schedule and the gadget alphabet. -/
private theorem matrices (hg : T.Selects G) :
    ∃ (L R : Matrix V V F) (W : ℕ → Matrix V V F) (L' R' : Matrix V V F),
      L' * L = 1 ∧ R * R' = 1 ∧
      (∀ j, j < H → ∀ a b,
        (L * (Matrix.of fun s t => if G s t then W j s t else 0) * R) a b =
          if a = b ∧ T.level a = j then 1 else 0) ∧
      (∀ j, j < H → ∀ a b, T.level a + T.level b ≠ 2 * j + 1 → (L * W j * R) a b = 0) := by
  refine ⟨1 - T.edges F 0, (1 - T.edges F 1)ᵀ, T.witness F,
    1 + T.edges F 0, (1 + T.edges F 1)ᵀ, T.basis_inv F 0, ?_, ?_, ?_⟩
  · rw [← transpose_mul, basis_inv, transpose_one]
  · intro j hj a b
    rw [T.witness_gadget F hg hj, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    simp only [term_transform, ite_and, sum_ite_eq, mem_filter, mem_univ, true_and]
    split_ifs <;> grind
  · intro j hj a b hne
    rw [witness, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    apply sum_eq_zero
    intro v hv
    rw [term_transform, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    have h := (mem_filter.mp hv).2
    have hl := T.level_parent (v := v) (by omega)
    unfold left right at hne
    split at hne <;> omega

end Tree

/-- The root is its own parent by convention. -/
private def parent (v : Vertex H) : Vertex H :=
  if h : level v < H then
    ⟨⟨level v + 1, by omega⟩, ⟨v.2.val / 2, by
      have hb := v.2.isLt
      change v.2.val < 2 ^ (H - level v) at hb
      change v.2.val / 2 < 2 ^ (H - (level v + 1))
      rw [show H - level v = H - (level v + 1) + 1 by omega, pow_succ] at hb
      omega⟩⟩
  else v

private theorem level_parent {v : Vertex H} (hv : level v < H) :
    level (parent v) = level v + 1 := by
  rw [parent, dite_eq_left hv]
  rfl

private def digit (v : Vertex H) : ℕ := v.2.val % 2

private theorem eq_of_parent_eq_of_digit_eq {u v : Vertex H}
    (hu : level u < H) (hv : level v < H)
    (hp : parent u = parent v) (hd : digit u = digit v) : u = v := by
  have hq := congrArg (fun x : Vertex H => x.2.val) hp
  rw [parent, dite_eq_left hu, parent, dite_eq_left hv] at hq
  change u.2.val / 2 = v.2.val / 2 at hq
  have hl := congrArg level hp
  rw [level_parent hu, level_parent hv] at hl
  obtain ⟨i, a⟩ := u
  obtain ⟨j, b⟩ := v
  have hij : i = j := Fin.ext (Nat.succ.inj hl)
  subst j
  have hab : a = b := by
    change a.val / 2 = b.val / 2 at hq
    change a.val % 2 = b.val % 2 at hd
    exact Fin.ext (by omega)
  rw [hab]

private def tree : Tree (Vertex H) H where
  level := level
  parent := parent
  digit := digit
  digit_lt v := by unfold digit; omega
  level_parent := level_parent
  siblings := eq_of_parent_eq_of_digit_eq

/-- Two bits for a position (including the parent), one wire bit and one tag bit. -/
private def row (u : Vertex H) : Fin 16 :=
  ⟨tree.pos 0 u + 4 * tree.wire 0 u + 8 * tree.tag 0 u, by
    have := tree.pos_lt 0 u
    have := tree.wire_lt 0 u
    unfold Tree.tag
    omega⟩

private def table (t : Vertex H) (i : Fin 16) : Bool :=
  if i.val / 8 = tree.tag 1 t then decide (i.val % 4 = tree.wire 1 t)
  else decide (tree.pos 1 t = i.val / 4 % 2)

private theorem table_row (u t : Vertex H) :
    table t (row u) = true ↔
      if tree.tag 0 u = tree.tag 1 t then tree.pos 0 u = tree.wire 1 t else tree.pos 1 t = tree.wire 0 u := by
  have hp := tree.pos_lt 0 u
  have hw := tree.wire_lt 0 u
  have ht : (row u).val / 8 = tree.tag 0 u := by unfold row; dsimp; omega
  have hp' : (row u).val % 4 = tree.pos 0 u := by unfold row; dsimp; omega
  have hw' : (row u).val / 4 % 2 = tree.wire 0 u := by unfold row; dsimp; omega
  simp only [table, ht, hp', hw']
  split <;> simp

private theorem selects : tree.Selects (fun u t : Vertex H => table t (row u)) := by
  intro s u t v hv h₁ h₂
  have hs : level v % 2 = s := hv.2
  obtain ⟨htag, hpos⟩ := tree.select hv h₁ h₂
  change (if s = 0 then table t (row u) else table u (row t)) = true ↔ u = v
  rcases show s = 0 ∨ s = 1 by omega with rfl | rfl
  · rw [ite_eq_left rfl, table_row, ite_eq_left (htag.mpr rfl)]
    exact hpos
  · have hne : tree.tag 0 t ≠ tree.tag 1 u := Ne.symm (mt htag.mp (by decide))
    rw [ite_eq_right (by decide), table_row, ite_eq_right hne]
    exact hpos

end AlternatingTree

open AlternatingTree

/-- In one common pair of bases, the `j`-th matrix is supported at level sum
`2*j+1`, but masking it by the index gadget gives the diagonal projector at level `j`.
Physical rows and columns can repeat gadget letters. In particular the alphabet
does not grow with the height `H` of the tree. -/
public theorem exists_alternatingTree (F : Type*) [CommRing F] (H : ℕ) :
    ∃ (x : Vertex H → Fin 16) (y : Vertex H → Fin 16 → Bool)
      (L R : Matrix (Vertex H) (Vertex H) F)
      (W : ℕ → Matrix (Vertex H) (Vertex H) F)
      (L' R' : Matrix (Vertex H) (Vertex H) F),
      L' * L = 1 ∧ R * R' = 1 ∧
      (∀ j, j < H → ∀ a b,
        (L * (Matrix.of fun s t => if y t (x s) then W j s t else 0) * R) a b =
          if a = b ∧ level a = j then 1 else 0) ∧
      (∀ j, j < H → ∀ a b, level a + level b ≠ 2 * j + 1 → (L * W j * R) a b = 0) := by
  exact ⟨row, table, tree.matrices F selects⟩

end Cslib.Communication.Lifting
