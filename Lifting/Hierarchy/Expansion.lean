/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.Formula

/-!
# Reversing the top gate by distributing over the second layer

For an AND of ORs, guess one successful child of each OR simultaneously.
At higher depths this merges the remaining ANDs. The bound depends on the
fan-in of the first two layers and holds for any positive number of
additional alternating levels.
-/

public section

namespace Cslib.Communication.Hierarchy

variable {X Y : Type} {k t : ℕ} {f : X → Y → Prop}

private theorem rectangle_at_depth (h : S 0 t f) (d : ℕ) (hd : 1 ≤ d) : S d 1 f := by
  classical
  rw [S] at h
  obtain ⟨a, b, hab⟩ := h
  have hs := S.enumerate hd (t := 1) (show Fintype.card Bool ≤ 2 ^ 1 by simp)
    (fun x y : Bool => x = true ∧ y = true)
  apply (hs.pull (fun x => decide (a x)) (fun y => decide (b y))).congr
  simp [hab]

/-- An extra level costs at most one bit to replace the changed leaves. -/
theorem S.promote (hf : S k t f) : S (k + 1) (t + 1) f := by
  induction k generalizing f with
  | zero => exact (rectangle_at_depth hf _ (by decide)).mono (by omega)
  | succ k ih =>
    rw [S] at hf
    obtain ⟨g, hg, he⟩ := hf
    cases k with
    | zero =>
      have h := S.merge (g := g) (b := t) (by decide : 1 ≤ 2) (by simp)
        (fun i => rectangle_at_depth (hg i) _ (by decide))
      exact h.congr fun x y => by simp [he, branch]
    | succ k =>
      obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le (show
        Fintype.card (Fin (2 ^ t)) ≤ Fintype.card (Fin (2 ^ (t + 1))) by
        simp only [Fintype.card_fin]
        exact Nat.pow_le_pow_right (by decide) (by omega))
      obtain ⟨e, he'⟩ : ∃ e : Fin (2 ^ (t + 1)) → Fin (2 ^ t), Function.Surjective e :=
        ⟨_, Function.invFun_surjective i.injective⟩
      rw [S]
      refine ⟨g ∘ e, fun j => ih (hg (e j)), ?_⟩
      intro x y
      simp only [he, branch, Nat.succ_ne_zero, ite_false, Function.comp_apply]
      exact he'.exists

/-- Intersect one chosen branch per OR. At the bottom this is a rectangle.
Otherwise, merge the remaining ANDs and add a redundant top OR. -/
private theorem chosen_branches (g : Fin (2 ^ t) → X → Y → Prop)
    (hg : ∀ i, S k t (g i)) :
    S (k + 2) (2 * t + 1) (fun x y => ∀ i, branch k (g i x y)) := by
  classical
  cases k with
  | zero =>
    simp only [S] at hg
    choose a b hab using hg
    apply S.mono _ (by omega : 1 ≤ 2 * t + 1)
    apply rectangle_at_depth (t := t) _ _ (by decide)
    rw [S]
    refine ⟨fun x => ∀ i, a i x, fun y => ∀ i, b i y, ?_⟩
    simp [branch, hab, forall_and]
  | succ k =>
    have h := S.merge (g := g) (b := t) (by omega) (by simp) hg
    rw [S]
    refine ⟨fun _ x y => ∃ i, g i x y, fun _ => h.promote.mono (by omega), ?_⟩
    intro x y
    simp [branch]

/-- At every depth of at least two, cost `t` with top AND gives cost at most
`t * 2 ^ t + (2 * t + 1)` with top OR. In particular for the complete tree
on `N = (2 ^ t) ^ k` input bits per player, this is `O(N^(1/k) log N)`. -/
theorem P.flip_upper (hf : P k t f) (hk : 2 ≤ k) : S k (t * 2 ^ t + (2 * t + 1)) f := by
  classical
  obtain _ | _ | k := k
  · omega
  · omega
  unfold P at hf
  rw [S] at hf
  obtain ⟨g, hg, hfg⟩ := hf
  simp only [S] at hg
  choose h hh hgh using hg
  let R := fun (e : Fin (2 ^ t) → Fin (2 ^ t)) (x : X) (y : Y) =>
    ∀ i, branch k (h i (e i) x y)
  have hc : Fintype.card (Fin (2 ^ t) → Fin (2 ^ t)) ≤ 2 ^ (t * 2 ^ t) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.pow_mul]
  have hr (e) : S (k + 2) (2 * t + 1) (R e) :=
    chosen_branches (fun i => h i (e i)) (fun i => hh i (e i))
  apply (S.merge (g := R) (by omega) hc hr).congr
  intro x y
  have he : f x y ↔ ∀ i, g i x y := by
    simpa [branch] using not_congr (hfg x y)
  rw [he]
  constructor
  · rintro ⟨e, he⟩ i
    exact (hgh i x y).mpr ⟨e i, he i⟩
  · intro hall
    choose e he using fun i => (hgh i x y).mp (hall i)
    exact ⟨e, he⟩

/-- The dual bound by complementation. -/
theorem S.flip_upper (hf : S k t f) (hk : 2 ≤ k) : P k (t * 2 ^ t + (2 * t + 1)) f :=
  P.flip_upper (hf.congr fun _ _ => not_not.symm) hk

end Cslib.Communication.Hierarchy
