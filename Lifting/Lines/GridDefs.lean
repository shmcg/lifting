/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Data.ZMod.Basic

/-!
# An explicit table version of End of Potential Line

There are `L+2` layers, each a cycle of `2*L+1` positions. From layer `k`
a vertex can go straight or advance by `k+1` around the cycle. The final
step is straight. Each vertex stores a predecessor and a successor, with
two bits per field. An edge is retained only when both fields agree.
-/

@[expose] public section

namespace Cslib.Communication.Lifting.Lines.Grid

abbrev Pos (L : ℕ) := ZMod (2 * L + 1)
abbrev Vertex (L : ℕ) := Fin (L + 2) × Pos L

/-- After the vertex, the first bit selects successor (true) or predecessor
(false), and the second selects direction (true) or presence (false). -/
abbrev Coord (L : ℕ) := Vertex L × Bool × Bool

def start (L : ℕ) : Vertex L := (0, 0)

variable {L : ℕ}

/-- Displacement from layer `k` to layer `k+1`. -/
def shift (k : ℕ) (s : Bool) : Pos L := if s then ↑(k+1) else 0

/-- Candidate endpoint. Only used at a layer with a next layer. -/
def step (v : Vertex L) (s : Bool) : Vertex L :=
  (⟨min (v.1.val + 1) (L + 1), by omega⟩, v.2 + shift v.1.val s)

/-- Validated successor and predecessor. A shifted step in the final
transition is an invalid code and never gives an edge. -/
def edge (z : Coord L → Bool) (v w : Vertex L) : Prop :=
  v.1.val ≤ L ∧ z (v, true, false) = true ∧
  w = step v (z (v, true, true)) ∧ z (w, false, false) = true ∧
  z (w, false, true) = z (v, true, true) ∧
  (v.1.val = L → z (v, true, true) = false)

/-- Report the start if isolated, or any other nonisolated source or sink.
In particular any number of paths and isolated vertices is allowed. -/
def relation (z : Coord L → Bool) (v : Vertex L) : Prop :=
  (v = start L ∧ ¬ ∃ w, edge z v w) ∨
  (v ≠ start L ∧ ((∃ u, edge z u v) ↔ ¬ ∃ w, edge z v w))

/-- Every retained edge increases the potential by exactly one. -/
theorem potential {z : Coord L → Bool} {v w : Vertex L} (h : edge z v w) :
    w.1.val = v.1.val + 1 := by
  rw [h.2.2.1]
  exact min_eq_left (Nat.succ_le_succ h.1)

private def back (w : Vertex L) (s : Bool) : Vertex L :=
  (⟨w.1.val - 1, by omega⟩, w.2 - shift (w.1.val - 1) s)

/-- The same two sets of at most two neighbors work for every input. -/
theorem bounded_degree (v : Vertex L) :
    ∃ S T : Finset (Vertex L), S.card ≤ 2 ∧ T.card ≤ 2 ∧
      ∀ z w, (edge z v w → w ∈ S) ∧ (edge z w v → w ∈ T) := by
  classical
  refine ⟨Finset.univ.image (step v), Finset.univ.image (back v),
    Finset.card_image_le.trans (by simp), Finset.card_image_le.trans (by simp), ?_⟩
  intro z w
  constructor
  · exact fun h => Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h.2.2.1.symm⟩
  · intro h
    refine Finset.mem_image.mpr ⟨z (w, true, true), Finset.mem_univ _, ?_⟩
    have hp := potential h
    have hx := congrArg Prod.snd h.2.2.1
    simp only [step] at hx
    apply Prod.ext
    · exact Fin.ext (show v.1.val - 1 = w.1.val by omega)
    · simp only [back, hp, Nat.add_sub_cancel, hx, add_sub_cancel_right]

theorem successor_unique {z : Coord L → Bool} {v w w' : Vertex L}
    (h : edge z v w) (h' : edge z v w') : w = w' :=
  h.2.2.1.trans h'.2.2.1.symm

theorem predecessor_unique {z : Coord L → Bool} {v v' w : Vertex L}
    (h : edge z v w) (h' : edge z v' w) : v = v' := by
  obtain ⟨hv, _, hw, _, hd, _⟩ := h
  obtain ⟨hv', _, hw', _, hd', _⟩ := h'
  rw [← hd] at hw
  rw [← hd'] at hw'
  have he := hw.symm.trans hw'
  have hl := congrArg (fun x : Vertex L => x.1.val) he
  have hp := congrArg (fun x : Vertex L => x.2) he
  simp only [step] at hl hp
  have hk : v.1.val = v'.1.val := by omega
  rw [hk] at hp
  exact Prod.ext (Fin.ext hk) (add_right_cancel hp)

theorem no_predecessor_start {z : Coord L → Bool} (v : Vertex L) :
    ¬ edge z v (start L) := by
  intro h
  have he := congrArg (fun x : Vertex L => x.1.val) h.2.2.1
  simp only [step, start, Fin.val_zero] at he
  omega

end Cslib.Communication.Lifting.Lines.Grid
