/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Noise

/-!
# Robust split graphs
The Boolean graph records which proof labels can coexist on one side
of a split.  Unambiguity rules out coexistence on the other side.
-/

@[expose] public section

noncomputable section
namespace UAM
open Finset
open scoped Classical

variable {n c : ℕ}

def fits (x D : W n) : Prop := ∀ i, x i = true → D i = true

def coactive (A : W n → Fin (2^c) → Bool) (i j : Fin (2^c)) (D : W n) : Prop :=
  ∃ x, fits x D ∧ A x i = true ∧ A x j = true

def graph (C : Cover n c) (i j : Fin (2^c)) (E : W n) : ℝ :=
  if i = j then 1/2 else if coactive C.A i j E then 1 else 0

lemma graph_bound (C : Cover n c) (i j : Fin (2^c)) (E : W n) :
    0 ≤ graph C i j E ∧ graph C i j E ≤ 1 := by
  unfold graph
  split
  · norm_num
  · split <;> norm_num

def good (C : Cover n c) (D x y : W n) : Prop :=
  (∀ i j, i ≠ j → C.A x i = true → C.A x j = true →
      95 / 100 ≤ smooth (tau c) D (graph C i j)) ∧
  (∀ i j, i ≠ j → C.B y i = true → C.B y j = true →
      smooth (tau c) D (graph C i j) ≤ 5 / 100)

lemma good.left {C : Cover n c} {D x y : W n} (h : good C D x y) :
    ∀ i j, i ≠ j → C.A x i = true → C.A x j = true →
      95 / 100 ≤ smooth (tau c) D (graph C i j) := h.1

lemma good.right {C : Cover n c} {D x y : W n} (h : good C D x y) :
    ∀ i j, i ≠ j → C.B y i = true → C.B y j = true →
      smooth (tau c) D (graph C i j) ≤ 5 / 100 := h.2

end UAM
