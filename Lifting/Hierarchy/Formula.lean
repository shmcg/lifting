/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.Basic

/-! # Local substitutions, fan-in padding, and merging top gates -/

@[expose] public section

namespace Cslib.Communication.Hierarchy

variable {X Y X' Y' : Type} {k t b : ℕ} {f : X → Y → Prop}

theorem S.pull (h : S k t f) (a : X' → X) (b : Y' → Y) :
    S k t (fun x y => f (a x) (b y)) := by
  induction k generalizing f with
  | zero =>
    rw [S] at h ⊢
    obtain ⟨u, v, huv⟩ := h
    exact ⟨u ∘ a, v ∘ b, fun x y => huv _ _⟩
  | succ k ih =>
    rw [S] at h ⊢
    obtain ⟨g, hg, he⟩ := h
    exact ⟨fun i x y => g i (a x) (b y), fun i => ih (hg i), fun x y => he _ _⟩

theorem S.congr {g : X → Y → Prop} (h : S k t f) (e : ∀ x y, f x y ↔ g x y) :
    S k t g := by
  rwa [show g = f from funext fun x => funext fun y => propext (e x y).symm]

private theorem exists_index {ι : Type} [Fintype ι] [Nonempty ι] {n : ℕ}
    (h : Fintype.card ι ≤ n) : ∃ e : Fin n → ι, Function.Surjective e := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin n) by simpa)
  exact ⟨_, Function.invFun_surjective i.injective⟩

theorem S.mono (h : S k t f) (hle : t ≤ b) : S k b f := by
  induction k generalizing f with
  | zero => simpa only [S] using h
  | succ k ih =>
    rw [S] at h ⊢
    obtain ⟨g, hg, he⟩ := h
    obtain ⟨e, surj⟩ := exists_index (ι := Fin (2^t)) (n := 2^b)
      (by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right (by decide) hle)
    refine ⟨g ∘ e, fun i => ih (hg (e i)), ?_⟩
    intro x y
    rw [he]
    exact surj.exists

/-- An outer existential guess is absorbed by the top OR. -/
theorem S.merge {ι : Type} [Fintype ι] [Nonempty ι] {g : ι → X → Y → Prop}
    (hk : 1 ≤ k) (hι : Fintype.card ι ≤ 2^b) (hg : ∀ i, S k t (g i)) :
    S k (b+t) (fun x y => ∃ i, g i x y) := by
  classical
  cases k with
  | zero => omega
  | succ k =>
    simp only [S] at hg ⊢
    choose c hc he using hg
    obtain ⟨e, surj⟩ := exists_index (ι := ι × Fin (2^t)) (n := 2^(b+t)) (by
      rw [Fintype.card_prod, Fintype.card_fin, pow_add]
      exact Nat.mul_le_mul_right _ hι)
    refine ⟨fun i => c (e i).1 (e i).2,
      fun i => (hc _ _).mono (Nat.le_add_left _ _), ?_⟩
    intro x y
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := (he i x y).mp hi
      obtain ⟨l, hl⟩ := surj (i,j)
      exact ⟨l, by simpa only [hl] using hj⟩
    · rintro ⟨l, hl⟩
      exact ⟨(e l).1, (he _ x y).mpr ⟨(e l).2, hl⟩⟩

/-- The elementary upper bound from sending the left input. At higher levels
the opposite polarity is padded using repeated copies of a single child. -/
theorem S.enumerate [Fintype X] [Nonempty X] (hk : 1 ≤ k) (hX : Fintype.card X ≤ 2^t)
    (f : X → Y → Prop) : S k t f := by
  induction k generalizing f with
  | zero => omega
  | succ k ih =>
    rw [S]
    cases k with
    | zero =>
      obtain ⟨e, surj⟩ := exists_index hX
      refine ⟨fun i x y => x = e i ∧ f (e i) y, ?_, ?_⟩
      · intro i
        rw [S]
        exact ⟨_, _, fun _ _ => Iff.rfl⟩
      · intro x y
        obtain ⟨i, rfl⟩ := surj x
        exact ⟨fun h => ⟨i, rfl, h⟩, by rintro ⟨j, hx, hy⟩; rwa [hx]⟩
    | succ k =>
      refine ⟨fun _ x y => ¬f x y, fun _ => ih (by omega) _, ?_⟩
      simp [branch]

/-- Minimum cost on nonempty finite left domains, used at positive depths. -/
noncomputable def cost (k : ℕ) [Fintype X] [Nonempty X] (f : X → Y → Prop) : ℕ := by
  classical
  exact if h : 1 ≤ k then Nat.find (show ∃ t, S k t f from
    ⟨_, S.enumerate h (Nat.le_pow_clog (by decide : 1 < 2) _) f⟩) else 0

theorem cost_spec [Fintype X] [Nonempty X] (hk : 1 ≤ k) (f : X → Y → Prop) :
    S k (cost k f) f := by
  classical
  unfold cost
  rw [dite_eq_left hk]
  exact Nat.find_spec (p := fun t => S k t f) ⟨_, S.enumerate hk (Nat.le_pow_clog (by decide : 1 < 2) _) f⟩

theorem S.cost_le [Fintype X] [Nonempty X] (h : S k t f) : cost k f ≤ t := by
  classical
  unfold cost
  split
  · exact Nat.find_min' _ h
  · exact Nat.zero_le _

end Cslib.Communication.Hierarchy
