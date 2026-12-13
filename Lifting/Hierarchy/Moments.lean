/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.MomentCover
public import Lifting.Hierarchy.MomentSpan
public import Lifting.Hierarchy.MomentOperators
public import Lifting.Hierarchy.Formula

/-!
# An exact rank criterion for second-level witnesses

Only moments of sets of size at most three times the row degree enter the
matrix. Larger sets can always be given moment zero. This formulation
requires neither positivity nor an ordering of the field.
-/

@[expose] public section

namespace Cslib.Communication.Hierarchy

open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The set `V` is to be covered and `W` is to be left uncovered. Both are
predicates on pairs. The moment indices are sets of elements of `V`. -/
def MomentBound (F : Type) [Field F] (V W : X → Y → Prop) (K d : ℕ) : Prop :=
  ∃ μ : Finset (Vertices V) → F, (∀ v, μ {v} ≠ 0) ∧
    (∀ A : Finset (Vertices V), ∀ v ∈ A, ∀ w ∈ A, conflict W v w → μ A = 0) ∧
    (moment μ d (2*d)).rank ≤ K

/-- A cover by K rectangles exists exactly when the corresponding moment
conditions are feasible at rank at most K. Take d = ceil(log₂ (K+1)) for K ≥ 1. -/
theorem cover_iff_moments (F : Type) [Field F] {V W : X → Y → Prop}
    {d K : ℕ} (hd : 0 < d) (hK : K < 2^d) :
    AvoidingCover V W K ↔ MomentBound F V W K d := by
  rw [cover_iff_coloring]
  constructor
  · rintro ⟨c, hc⟩
    exact moments_of_coloring F d c hc
  · rintro ⟨μ, hv, he, hr⟩
    have hs := moment_span μ d hd (hr.trans_lt hK)
    obtain ⟨c, hc⟩ := color_of_moment_span hd hs (conflict W) hv he
    exact ⟨Fin.castLE hr ∘ c, fun v w h e => hc v w h (Fin.castLE_injective _ e)⟩

omit [Fintype X] [Fintype Y] in
/-- A witness avoiding all of V and including all of W. It can accept more
than W provided it never accepts a point in V. -/
theorem cover_iff_witness {V W : X → Y → Prop} {t : ℕ} :
    AvoidingCover V W (2^t) ↔
      ∃ H : X → Y → Prop, P 1 t H ∧ (∀ x y, V x y → ¬ H x y) ∧
        ∀ x y, W x y → H x y := by
  constructor
  · rintro ⟨A, B, hV, hW⟩
    refine ⟨fun x y => ¬ ∃ i, A i x ∧ B i y, ?_,
      fun x y h hno => hno (hV x y h), ?_⟩
    · unfold P
      rw [S]
      exact ⟨fun i x y => A i x ∧ B i y,
        fun i => by rw [S]; exact ⟨A i, B i, fun _ _ => Iff.rfl⟩,
        fun _ _ => by simp [branch]⟩
    · rintro x y hw ⟨i, hi, hj⟩
      exact hW _ _ _ hi hj hw
  · rintro ⟨H, hp, hv, hw⟩
    unfold P at hp
    rw [S] at hp
    obtain ⟨g, hg, he⟩ := hp
    simp only [S] at hg
    choose A B hab using hg
    simp only [branch, ite_true, hab] at he
    exact ⟨A, B, fun x y h => (he x y).mp (hv x y h),
      fun i x y ha hb h => (he x y).mpr ⟨i, ha, hb⟩ (hw x y h)⟩

/-- Complete characterization of a depth-two OR-rooted protocol. Each member
of a cover of the positive inputs needs its own consistent moment matrix. -/
theorem sigma_two_iff_moments (F : Type) [Field F] {f : X → Y → Prop} {t : ℕ} :
    S 2 t f ↔ ∃ W : Fin (2^t) → X → Y → Prop,
      (∀ x y, f x y ↔ ∃ i, W i x y) ∧
      ∀ i, MomentBound F (fun x y => ¬f x y) (W i) (2^t) (t+1) := by
  have hK : 2^t < 2^(t+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  simp_rw [← cover_iff_moments F (Nat.succ_pos t) hK, cover_iff_witness]
  rw [S]
  simp only [branch, Nat.succ_ne_zero, ite_false]
  constructor
  · rintro ⟨g, hg, he⟩
    refine ⟨fun i x y => ¬g i x y, he, fun i => ⟨_, ?_, ?_, fun _ _ => id⟩⟩
    · exact (hg i).congr fun _ _ => not_not.symm
    · exact fun x y hn hi => hn ((he x y).mpr ⟨i, hi⟩)
  · rintro ⟨W, hw, h⟩
    choose H hp hv he using h
    refine ⟨fun i x y => ¬H i x y, hp, fun x y => ?_⟩
    simp only [not_not]
    constructor
    · intro hf
      obtain ⟨i, hi⟩ := (hw _ _).mp hf
      exact ⟨i, he i x y hi⟩
    · rintro ⟨i, hi⟩
      exact by_contra fun hn => hv i x y hn hi

end Cslib.Communication.Hierarchy
