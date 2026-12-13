/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.Formula

/-!
# Complete alternating formulas

Each player gets a separate bit at each leaf of a complete tree. A local
substitution can put any rectangle at a leaf by supplying its two membership
bits. Thus a lower bound against the opposite polarity for any relation
transfers to the single fixed tree of the same depth and fan-in.
-/

@[expose] public section

namespace Cslib.Communication.Hierarchy

/-- One bit per leaf of a depth-`k` tree of fan-in `2 ^ t`. -/
def Input : ℕ → ℕ → Type
  | 0, _ => Bool
  | k + 1, t => Fin (2 ^ t) → Input k t

instance instFintypeInput : (k t : ℕ) → Fintype (Input k t)
  | 0, _ => inferInstanceAs (Fintype Bool)
  | k + 1, t =>
    letI := instFintypeInput k t
    inferInstanceAs (Fintype (Fin (2 ^ t) → Input k t))

/-- The player has exactly `(2 ^ t) ^ k` input bits. -/
theorem card_input (k t : ℕ) : Fintype.card (Input k t) = 2 ^ ((2 ^ t) ^ k) := by
  induction k with
  | zero => exact (Fintype.card_bool.trans (by simp))
  | succ k ih =>
    change Fintype.card (Fin (2 ^ t) → Input k t) = _
    rw [Fintype.card_fun, Fintype.card_fin, ih, pow_succ (2 ^ t) k, pow_mul]

instance instNonemptyInput (k t : ℕ) : Nonempty (Input k t) :=
  Fintype.card_pos_iff.mp (by rw [card_input]; exact Nat.pow_pos (by decide))

/-- The complete OR-rooted formula. At depth zero the two leaf bits are ANDed. -/
def tree : (k t : ℕ) → Input k t → Input k t → Prop
  | 0, _, x, y => x = true ∧ y = true
  | k + 1, t, x, y => ∃ i, branch k (tree k t (x i) (y i))

/-- The complete AND-rooted formula, dual to `tree`. -/
def U (k t : ℕ) (x y : Input k t) : Prop := ¬ tree k t x y

/-- Encode one arbitrary formula into the complete tree by local functions. -/
theorem S.to_tree {X Y : Type} {k t : ℕ} {f : X → Y → Prop} (h : S k t f) :
    ∃ (a : X → Input k t) (b : Y → Input k t), ∀ x y, f x y ↔ tree k t (a x) (b y) := by
  classical
  induction k generalizing f with
  | zero =>
    rw [S] at h
    obtain ⟨r, s, hrs⟩ := h
    refine ⟨fun x => decide (r x), fun y => decide (s y), fun x y => ?_⟩
    change f x y ↔ decide (r x) = true ∧ decide (s y) = true
    simp only [decide_eq_true_eq, hrs]
  | succ k ih =>
    rw [S] at h
    obtain ⟨g, hg, hfg⟩ := h
    choose a b hab using fun i => ih (hg i)
    refine ⟨fun x i => a i x, fun y i => b i y, fun x y => ?_⟩
    change f x y ↔ ∃ i, branch k (tree k t (a i x) (b i y))
    rw [hfg]
    exact exists_congr fun i => by rw [hab i]

/-- Every local substitution into the complete tree realizes a formula. -/
theorem S.of_tree {X Y : Type} {k t : ℕ} {f : X → Y → Prop}
    (a : X → Input k t) (b : Y → Input k t) (hf : ∀ x y, f x y ↔ tree k t (a x) (b y)) :
    S k t f := by
  induction k generalizing f with
  | zero =>
    rw [S]
    exact ⟨fun x => a x = true, fun y => b y = true, hf⟩
  | succ k ih =>
    rw [S]
    refine ⟨fun i x y => tree k t (a x i) (b y i), ?_, hf⟩
    intro i
    exact ih (fun x => a x i) (fun y => b y i) (fun _ _ => Iff.rfl)

/-- Local reductions to a complete AND-rooted formula. -/
theorem P.to_U {X Y : Type} {k t : ℕ} {f : X → Y → Prop} (h : P k t f) :
    ∃ (a : X → Input k t) (b : Y → Input k t), ∀ x y, f x y ↔ U k t (a x) (b y) := by
  obtain ⟨a, b, hab⟩ := S.to_tree h
  refine ⟨a, b, fun x y => ?_⟩
  rw [U, ← hab, not_not]

/-- The complete formula is in the AND-rooted class of the indicated cost. -/
theorem U_mem (k t : ℕ) : P k t (U k t) := by
  apply S.of_tree id id
  intro x y
  exact not_not

/-- An opposite-polarity upper bound for the complete formula applies to every relation
with the given AND-rooted cost. -/
theorem U_hard {X Y : Type} {f : X → Y → Prop} {k t b : ℕ} (hf : P k t f)
    (h : S k b (U k t)) : S k b f := by
  obtain ⟨u, v, huv⟩ := hf.to_U
  exact (h.pull u v).congr fun x y => (huv x y).symm

/-- The usual square Tribes relation requires a common one in each row. -/
def tribes (n : ℕ) (x y : Fin n → Fin n → Bool) : Prop :=
  ∀ i, ∃ j, x i j = true ∧ y i j = true

theorem U_two (t : ℕ) : U 2 t = tribes (2 ^ t) := by
  funext x y
  apply propext
  simp [U, tree, branch, tribes]
  rfl

theorem tribes_mem (t : ℕ) : P 2 t (tribes (2 ^ t)) := by
  rw [← U_two]
  exact U_mem 2 t

theorem tribes_hard {X Y : Type} {f : X → Y → Prop} {t b : ℕ} (hf : P 2 t f)
    (h : S 2 b (tribes (2 ^ t))) : S 2 b f := by
  rw [← U_two] at h
  exact U_hard hf h

end Cslib.Communication.Hierarchy
