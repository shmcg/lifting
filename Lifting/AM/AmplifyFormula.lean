/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.Formula

/-!
# Majority of three rectangle unions

For a fixed public tape a majority proof names two successful trials and gives
an accepting rectangle in each. The communication cost is at most `2t + 2`.
-/

@[expose] public section

namespace Cslib.Communication.Hierarchy.AM

variable {X Y : Type} {t : ℕ} {f g h : X → Y → Prop}

theorem union_or (hf : S 1 t f) (hg : S 1 t g) :
    S 1 (t + 1) (fun x y => f x y ∨ g x y) := by
  let choices : Bool → X → Y → Prop := fun b => if b then f else g
  have hall : ∀ b, S 1 t (choices b) := by
    rintro (_|_) <;> simp [choices, hf, hg]
  rw [Nat.add_comm]
  exact (S.merge (by decide) (by simp) hall).congr
    (fun x y => by simp [choices, Bool.exists_bool, or_comm])

theorem union_and (hf : S 1 t f) (hg : S 1 t g) :
    S 1 (t + t) (fun x y => f x y ∧ g x y) := by
  simp only [S, branch, ite_true] at hf hg
  obtain ⟨a, ha, he⟩ := hf
  obtain ⟨b, hb, hk⟩ := hg
  let test (i : Fin (2^t)) (x : X) (y : Y) := a i x y ∧ g x y
  have htest (i) : S 1 t (test i) := by
    rw [S]
    refine ⟨fun j x y => a i x y ∧ b j x y, ?_, fun x y => ?_⟩
    · intro j
      obtain ⟨l, r, hl⟩ := ha i
      obtain ⟨u, v, hu⟩ := hb j
      rw [S]
      refine ⟨fun x => l x ∧ u x, fun y => r y ∧ v y, fun x y => ?_⟩
      simp only [hl, hu, and_left_comm, and_comm]
    · simp [test, hk, branch, exists_and_left]
  exact (S.merge (by decide) (Fintype.card_fin _).le htest).congr
    (fun x y => by simp [test, he, exists_and_right])

def majority (A B C : Prop) : Prop := (A ∧ B) ∨ (A ∧ C) ∨ (B ∧ C)

theorem union_majority (hf : S 1 t f) (hg : S 1 t g) (hh : S 1 t h) :
    S 1 (t + t + 2) (fun x y => majority (f x y) (g x y) (h x y)) :=
  union_or ((union_and hf hg).mono (Nat.le_succ _))
    (union_or (union_and hf hh) (union_and hg hh))

end Cslib.Communication.Hierarchy.AM
