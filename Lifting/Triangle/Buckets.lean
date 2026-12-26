module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Small level sets for rounding a triangle

Give a row its **inclusive** rank, counting all rows with score at most this
row's score. Ties then receive a common rank. A bin of ranks has a minimum
score; only rows strictly above that score can contribute to the rounding
loss. Consequently a large tie at the minimum is free. This avoids perturbing
either player's scores, including the constant root.
-/

namespace TriangleLift
open Finset

variable {X : Type*}

private noncomputable def rank (a : X → ℝ) (U : Finset X) (x : X) : ℕ :=
  (U.filter fun y => a y ≤ a x).card

private theorem rank_pos (a : X → ℝ) (U : Finset X) {x : X} (hx : x ∈ U) :
    0 < rank a U x :=
  card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, le_rfl⟩⟩

private theorem one_bin (a : X → ℝ) (U : Finset X) (t : ℕ) (ht0 : 0 < t) (ht : t ≤ U.card)
    (i : ℕ) :
    ∃ (T : Finset X) (l : ℝ), T ⊆ U ∧ T.card = t ∧
      ∀ x ∈ U, (rank a U x - 1) / t = i →
        l ≤ a x ∧ (∃ y ∈ U, a y = l) ∧
        ∀ y ∈ U, l < a y → a y ≤ a x → y ∈ T := by
  classical
  let C := U.filter fun x => (rank a U x - 1) / t = i
  by_cases hne : C.Nonempty
  · obtain ⟨u, hu, huMin⟩ := C.exists_min_image a hne
    obtain ⟨v, hv, hvMax⟩ := C.exists_max_image a hne
    obtain ⟨huU, hui⟩ := mem_filter.mp hu
    obtain ⟨hvU, hvi⟩ := mem_filter.mp hv
    have huLow := Nat.div_mul_le_self (rank a U u - 1) t
    rw [hui] at huLow
    let low := U.filter fun y => a y ≤ a u
    let high := U.filter fun y => a y ≤ a v
    have hsub : low ⊆ high := by
      intro y hy
      obtain ⟨hyU, hyl⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hyU, hyl.trans (hvMax u hu)⟩
    have hsize : (high \ low).card ≤ t := by
      rw [card_sdiff_of_subset hsub]
      change rank a U v - rank a U u ≤ t
      have hvHigh := Nat.lt_div_mul_add (a := rank a U v - 1) ht0
      rw [hvi] at hvHigh
      have := rank_pos a U huU
      omega
    have hU : high \ low ⊆ U := sdiff_subset.trans (filter_subset _ _)
    obtain ⟨T, hT, hTU, hcard⟩ := exists_subsuperset_card_eq hU hsize ht
    refine ⟨T, a u, hTU, hcard, ?_⟩
    intro x hx hxi
    have hxC : x ∈ C := mem_filter.mpr ⟨hx, hxi⟩
    refine ⟨huMin x hxC, ⟨u, huU, rfl⟩, ?_⟩
    intro y hy hyl hyx
    apply hT
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hy, hyx.trans (hvMax x hxC)⟩,
      fun h => hyl.not_ge (mem_filter.mp h).2⟩
  · obtain ⟨T, _, hT, hcard⟩ := exists_subsuperset_card_eq (empty_subset U) (Nat.zero_le t) ht
    refine ⟨T, 0, hT, hcard, ?_⟩
    intro x hx hxi
    exact (hne ⟨x, mem_filter.mpr ⟨hx, hxi⟩⟩).elim

/-- The scores can be rounded to at most k public levels. Each loss interval
inside U is covered by one of at most k test sets of exact size |U|/k.
The rounding on U takes values in the image of a on U. -/
theorem buckets (a : X → ℝ) (U : Finset X) (k : ℕ) (hk : 0 < k) (hdiv : k ∣ U.card) :
    ∃ (L : Finset (Finset X)) (K : Finset ℝ) (level : X → ℝ),
      L.card ≤ k ∧ (∀ T ∈ L, T ⊆ U ∧ T.card * k = U.card) ∧ K.card ≤ k ∧
      ∀ x ∈ U, level x ∈ K ∧ level x ≤ a x ∧ (∃ y ∈ U, a y = level x) ∧
        ∃ T ∈ L, ∀ y ∈ U, level x < a y → a y ≤ a x → y ∈ T := by
  classical
  by_cases hU : U.Nonempty
  · let t := U.card / k
    have ht : 0 < t := Nat.div_pos (Nat.le_of_dvd (card_pos.mpr hU) hdiv) hk
    choose T l hT hcard hl using one_bin a U t ht (Nat.div_le_self _ _)
    let code (x : X) := (rank a U x - 1) / t
    refine ⟨(range k).image T, (range k).image l, fun x => l (code x),
      card_image_le.trans (card_range k).le, ?_, card_image_le.trans (card_range k).le, ?_⟩
    · intro D hD
      obtain ⟨i, _, rfl⟩ := mem_image.mp hD
      exact ⟨hT i, by rw [hcard i]; exact Nat.div_mul_cancel hdiv⟩
    · intro x hx
      have hi : code x ∈ range k := by
        have hx1 := rank_pos a U hx
        have hx2 : rank a U x ≤ U.card := card_filter_le _ _
        apply mem_range.mpr
        apply (Nat.div_lt_iff_lt_mul ht).mpr
        rw [show k * t = U.card from Nat.mul_div_cancel' hdiv]
        omega
      obtain ⟨h1, h2, h3⟩ := hl (code x) x hx rfl
      exact ⟨mem_image_of_mem l hi, h1, h2, T (code x), mem_image_of_mem T hi, h3⟩
  · rw [not_nonempty_iff_eq_empty.mp hU]
    exact ⟨∅, ∅, a, by simp⟩

end TriangleLift
