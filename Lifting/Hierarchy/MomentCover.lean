/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.MomentBasic

/-!
# Rectangle covers, conflict graphs and Boolean moments

A color class is a set of input pairs whose entire rectangular hull avoids
the prescribed surviving set. Assigning each covered input to one rectangle
gives a partition into such classes, even if the original rectangles overlap.
Counting classes containing a set of vertices gives moments in any field.
-/

@[expose] public section

namespace Cslib.Communication.Hierarchy

section Rectangles

variable {X Y : Type} {V W : X → Y → Prop} {K : ℕ}

/-- Pairs to be covered. -/
abbrev Vertices (V : X → Y → Prop) := {z : X × Y // V z.1 z.2}

/-- Two vertices cannot share a color if a crossed pair must survive. -/
def conflict (W : X → Y → Prop) (u v : Vertices V) : Prop :=
  W u.val.1 v.val.2 ∨ W v.val.1 u.val.2

theorem conflict_symm {u v : Vertices V} (h : conflict W u v) : conflict W v u :=
  Or.symm h

theorem not_conflict_self (h : ∀ x y, V x y → ¬ W x y) (v : Vertices V) : ¬ conflict W v v :=
  fun edge => h _ _ v.property (edge.elim id id)

/-- A family of rectangles covering all of `V` and none of `W`. -/
def AvoidingCover (V W : X → Y → Prop) (K : ℕ) : Prop :=
  ∃ (A : Fin K → X → Prop) (B : Fin K → Y → Prop),
    (∀ x y, V x y → ∃ i, A i x ∧ B i y) ∧ ∀ i x y, A i x → B i y → ¬ W x y

/-- This equivalence also handles overlapping `V` and `W`. A common point
creates a loop in the conflict relation and precludes an avoiding cover. -/
theorem cover_iff_coloring :
    AvoidingCover V W K ↔ ∃ c : Vertices V → Fin K, ∀ v w, conflict W v w → c v ≠ c w := by
  constructor
  · rintro ⟨A, B, covers, avoids⟩
    choose c hc using fun v : Vertices V => covers _ _ v.property
    refine ⟨c, ?_⟩
    intro v w he h
    obtain ⟨av, bv⟩ := hc v
    rw [h] at av bv
    exact he.elim (avoids _ _ _ av (hc w).2) (avoids _ _ _ (hc w).1 bv)
  · rintro ⟨c, hc⟩
    refine ⟨fun i x => ∃ v, c v = i ∧ v.val.1 = x,
      fun i y => ∃ v, c v = i ∧ v.val.2 = y, ?_, ?_⟩
    · intro x y hv
      let v : Vertices V := ⟨(x, y), hv⟩
      exact ⟨c v, ⟨v, rfl, rfl⟩, v, rfl, rfl⟩
    · rintro i x y ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ h
      exact hc v w (.inl h) (hv.trans hw.symm)

end Rectangles

/-- Count color classes containing every vertex in a given set. Each singleton
has count one, even over a small field. The common class label factors the
matrix through `Fin K`. -/
theorem moments_of_coloring {V : Type} [Fintype V] [DecidableEq V]
    {edge : V → V → Prop} {K : ℕ} (F : Type) [Field F] (d : ℕ)
    (c : V → Fin K) (h : ∀ v w, edge v w → c v ≠ c w) :
    ∃ μ : Finset V → F, (∀ v, μ {v} ≠ 0) ∧
      (∀ A : Finset V, ∀ v ∈ A, ∀ w ∈ A, edge v w → μ A = 0) ∧
      (moment μ d (2 * d)).rank ≤ K := by
  classical
  let I := fun (A : Finset V) (i : Fin K) => if ∀ v ∈ A, c v = i then (1 : F) else 0
  let μ := fun A => ∑ i, I A i
  refine ⟨μ, ?_, ?_, ?_⟩
  · intro v
    unfold μ
    rw [Finset.sum_eq_single (c v)]
    · simp [I]
    · intro i _ hi
      simp [I, Ne.symm hi]
    · simp
  · intro A v hv w hw he
    apply Finset.sum_eq_zero
    intro i _
    have hi : ¬ ∀ u ∈ A, c u = i :=
      fun e => h v w he ((e v hv).trans (e w hw).symm)
    exact ite_eq_right hi
  · let L : Matrix (Faces V d) (Fin K) F := Matrix.of fun A i => I A.val i
    let R : Matrix (Fin K) (Faces V (2 * d)) F := Matrix.of fun i B => I B.val i
    have fact : moment μ d (2 * d) = L * R := by
      ext A B
      rw [Matrix.mul_apply]
      change (∑ i, I (A.val ∪ B.val) i) = _
      apply Finset.sum_congr rfl
      intro i _
      simp only [L, R, Matrix.of_apply, I, Finset.forall_mem_union]
      rw [ite_and, ite_mul, one_mul, zero_mul]
    rw [fact]
    exact (Matrix.rank_mul_le_left L R).trans (L.rank_le_card_width.trans (Fintype.card_fin _).le)

end Cslib.Communication.Hierarchy
