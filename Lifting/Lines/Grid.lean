/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lifting.Lines.GridDefs

/-!
# Critical inputs for layered End of Potential Line

A Boolean string `b` traces one path from the start to a unique sink.
For neighbors in the Boolean cube the paths have different sinks. We
associate to their common cube edge a graph with two paths. At a fixed
`b`, the bit changes that produce these graphs are pairwise disjoint.
-/

@[expose] public section

namespace Cslib.Communication.Lifting.Lines.Grid

variable {L : ℕ}

/-- Each of the first L layers has a direction bit. The final step goes straight. -/
def choice (b : Fin L → Bool) (k : ℕ) : Bool := if h : k < L then b ⟨k, h⟩ else false

/-- The position of the path in layer k. -/
def position (b : Fin L → Bool) : ℕ → Pos L
  | 0 => 0
  | k + 1 => position b k + shift k (choice b k)

/-- Both fields of a potential edge are indexed by its departure layer. -/
def departure (r : ℕ) (outgoing : Bool) : ℕ :=
  if outgoing then r else r - 1

/-- Fill in the two ends of each edge. Unused fields carry two zero bits. -/
def path (b : Fin L → Bool) (c : Coord L) : Bool :=
  let r := c.1.1.val
  let d := c.2.1
  if c.1.2 = position b r ∧ (if d then r ≤ L else 0 < r) then
    if c.2.2 then choice b (departure r d) else true
  else false

/-- Terminal vertex of a critical input. -/
def sink (b : Fin L → Bool) : Vertex L := (Fin.last (L+1), position b (L+1))

/-- Move to the adjacent vertex of the Boolean cube in direction i. -/
def flip (b : Fin L → Bool) (i : Fin L) (j : Fin L) : Bool :=
  if j = i then !(b j) else b j

/-- All of the path taking the straight step at i, together with the
suffix of the other path starting in layer i+1 (zero-based indexing). -/
def combine (b₀ b₁ : Fin L → Bool) (i : Fin L) (c : Coord L) : Bool :=
  if i.val < departure c.1.1.val c.2.1 ∧ c.1.2 = position b₁ c.1.1.val
  then path b₁ c else path b₀ c

/-- Intermediate graph for an edge of the Boolean cube, accessible from either end. -/
def other (b : Fin L → Bool) (i : Fin L) : Coord L → Bool :=
  if b i then combine (flip b i) b i else combine b (flip b i) i

theorem flip_flip (b : Fin L → Bool) (i : Fin L) : flip (flip b i) i = b := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

theorem other_flip (b : Fin L → Bool) (i : Fin L) : other (flip b i) i = other b i := by
  unfold other
  rw [flip_flip, show flip b i i = !(b i) by simp [flip]]
  cases b i <;> rfl

private theorem choice_flip_ne (b : Fin L → Bool) (i : Fin L) (k : ℕ)
    (h : k ≠ i.val) : choice (flip b i) k = choice b k := by
  unfold choice
  split
  · simp [flip, Fin.ext_iff, h]
  · rfl

private theorem before (b : Fin L → Bool) (i : Fin L) {k : ℕ} (h : k ≤ i.val) :
    position (flip b i) k = position b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [position, position, ih (by omega), choice_flip_ne _ _ k (by omega)]

private def offset (b : Fin L → Bool) (i : Fin L) : Pos L :=
  if b i then -↑(i.val + 1) else ↑(i.val + 1)

private theorem offset_val (b : Fin L → Bool) (i : Fin L) :
    (offset b i).val = if b i then 2 * L - i.val else i.val + 1 := by
  have hc : ((i.val + 1 : ℕ) : Pos L).val = i.val + 1 :=
    ZMod.val_natCast_of_lt (by omega)
  have hn : ((i.val + 1 : ℕ) : Pos L) ≠ 0 := by
    intro e
    rw [e, ZMod.val_zero] at hc
    omega
  unfold offset
  split
  · let _ : NeZero ((i.val + 1 : ℕ) : Pos L) := ⟨hn⟩
    rw [ZMod.val_neg_of_ne_zero, hc]
    omega
  · exact hc

private theorem offset_ne_zero (b : Fin L → Bool) (i : Fin L) : offset b i ≠ 0 := by
  intro h
  have hv := offset_val b i
  rw [h, ZMod.val_zero] at hv
  split at hv <;> omega

private theorem offset_injective (b : Fin L → Bool) : Function.Injective (offset b) := by
  intro i j hij
  have hv := offset_val b i
  rw [hij, offset_val] at hv
  apply Fin.ext
  split at hv <;> split at hv <;> omega

/-- After a bit flip the remainder of the path is translated by a
nonzero offset depending on the direction. -/
private theorem after (b : Fin L → Bool) (i : Fin L) {k : ℕ} (h : i.val < k) :
    position (flip b i) k = position b k + offset b i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [position, position]
    by_cases e : k = i.val
    · subst k
      rw [before b i le_rfl]
      simp only [choice, i.isLt, dite_eq_left, flip, ↓reduceIte, shift, offset]
      cases b i <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, add_zero, add_neg_cancel_right]
    · rw [ih (by omega), choice_flip_ne _ _ k e, add_right_comm]

theorem sink_ne (b : Fin L → Bool) (i : Fin L) : sink b ≠ sink (flip b i) := by
  intro h
  have he : position b (L + 1) = position (flip b i) (L + 1) := congrArg Prod.snd h
  rw [after b i (by omega)] at he
  exact offset_ne_zero b i (add_left_cancel (he.symm.trans (add_zero _).symm))

private theorem before_path (b : Fin L → Bool) (i : Fin L) (c : Coord L)
    (h : departure c.1.1.val c.2.1 < i.val) :
    path (flip b i) c = path b c := by
  have hr : c.1.1.val ≤ i.val := by
    unfold departure at h
    split at h <;> omega
  simp only [path, before b i hr, choice_flip_ne b i _ h.ne]

private theorem change (b : Fin L → Bool) (i : Fin L) (c : Coord L)
    (hd : path b c ≠ other b i c) :
    if c.1.2 = position b c.1.1.val then departure c.1.1.val c.2.1 = i.val
    else c.1.2 = position b c.1.1.val + offset b i := by
  have hle : i.val ≤ departure c.1.1.val c.2.1 := by
    by_contra! h
    exact hd (by simp [other, ite_apply, combine, before_path b i c h, h.not_gt])
  split
  next hon =>
    by_contra hne
    have hlt := lt_of_le_of_ne hle (Ne.symm hne)
    have hr : i.val < c.1.1.val := by
      unfold departure at hlt
      split at hlt <;> omega
    have hno : c.1.2 ≠ position (flip b i) c.1.1.val := by
      rw [hon, after b i hr]
      intro e
      exact offset_ne_zero b i (add_left_cancel (e.symm.trans (add_zero _).symm))
    exact hd (by simp only [other, ite_apply, combine, hlt, hon]; simp [← hon, hno])
  next hoff =>
    have hother : c.1.2 = position (flip b i) c.1.1.val := by
      by_contra he
      exact hd (by simp [other, ite_apply, combine, hoff, he, path])
    have hr : i.val < c.1.1.val := by
      by_contra! h
      exact hoff (hother.trans (before b i h))
    exact hother.trans (after b i hr)

/-- At a fixed path, moves along distinct cube directions change disjoint
pointer fields, even if the two changes are tested on different bits. -/
theorem fields_disjoint (b : Fin L → Bool) {i j : Fin L} (hne : i ≠ j)
    (v : Vertex L) (d a a' : Bool) :
    path b (v,d,a) ≠ other b i (v,d,a) → path b (v,d,a') = other b j (v,d,a') := by
  intro hi
  by_contra hj
  have h := change b i (v,d,a) hi
  have k := change b j (v,d,a') hj
  apply hne
  dsimp only at h k
  split at h
  next hon =>
    rw [ite_eq_left hon] at k
    exact Fin.ext (h.symm.trans k)
  next hoff =>
    rw [ite_eq_right hoff] at k
    exact offset_injective b (add_left_cancel (h.symm.trans k))

/-- In particular the sets of changed Boolean coordinates are disjoint. -/
theorem changes_disjoint (b : Fin L → Bool) {i j : Fin L} (hne : i ≠ j) (c : Coord L) :
    path b c ≠ other b i c → path b c = other b j c :=
  fields_disjoint b hne c.1 c.2.1 c.2.2 c.2.2

private theorem path_edge (b : Fin L → Bool) (k : ℕ) (h : k ≤ L) :
    edge (path b) (⟨k, by omega⟩, position b k) (⟨k+1, by omega⟩, position b (k+1)) := by
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · simp [path, h]
  · apply Prod.ext
    · apply Fin.ext
      simp [step, min_eq_left (show k + 1 ≤ L + 1 by omega)]
    · simp [step, path, h, departure, position]
  · simp [path]
  · simp [path, h, departure]
  · intro hk
    change k = L at hk
    subst k
    simp [path, departure, choice]

private theorem out_path (b : Fin L → Bool) (v : Vertex L) :
    (∃ w, edge (path b) v w) ↔ (v.2 = position b v.1.val ∧ v.1.val ≤ L) := by
  constructor
  · rintro ⟨w, h⟩
    simpa [path] using h.2.1
  · rcases v with ⟨⟨k, hk⟩, a⟩
    rintro ⟨ha, h⟩
    change a = position b k at ha
    subst a
    exact ⟨_, path_edge b k h⟩

private theorem in_path (b : Fin L → Bool) (v : Vertex L) :
    (∃ u, edge (path b) u v) ↔ (v.2 = position b v.1.val ∧ 0 < v.1.val) := by
  constructor
  · rintro ⟨u, h⟩
    simpa [path] using h.2.2.2.1
  · rcases v with ⟨⟨k, hk⟩, a⟩
    rintro ⟨ha, h⟩
    change a = position b k at ha
    subst a
    change 0 < k at h
    cases k with
    | zero => omega
    | succ k => exact ⟨_, path_edge b k (by omega)⟩

/-- In the input with only the path for b, its sink is the sole valid output. -/
theorem critical (b : Fin L → Bool) (v : Vertex L) : relation (path b) v ↔ v = sink b := by
  rw [relation, out_path, in_path]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨hne, h⟩)
    · exact (h (by simp [start, position])).elim
    have hp : v.2 = position b v.1.val := by
      by_contra he
      exact he (h.mpr fun hw => he hw.1).1
    have hk : 0 < v.1.val := by
      by_contra! hzero
      have h0 : v.1.val = 0 := by omega
      exact hne (Prod.ext (Fin.ext h0) (by simpa [h0, position, start] using hp))
    have hlast : v.1.val = L + 1 := by
      have hbound : ¬ v.1.val ≤ L := fun he => h.mp ⟨hp, hk⟩ ⟨hp, he⟩
      omega
    exact Prod.ext (Fin.ext hlast) (by simpa [hlast, sink] using hp)
  · rintro rfl
    right
    constructor
    · intro he
      have bad : L + 1 = 0 := congrArg (fun w : Vertex L => w.1.val) he
      omega
    · simp [sink]

end Cslib.Communication.Lifting.Lines.Grid
