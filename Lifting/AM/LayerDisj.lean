/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.LayerTest
public import Lifting.AM.LayerEigen
public import Lifting.AM.LayerNodes
public import Lifting.AM.LayerAvg
public import Lifting.AM.WitnessOn
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localizing the witness obstruction to a sparse set of intersection sizes

Only intersections of size 1 or 400 j² need to obey soundness. On at
least one quarter of the tapes the ambiguous label sets from those
layers alone obey both lower bounds.
-/

@[expose] public noncomputable section
namespace Cslib.Communication.Hierarchy.AM

open Finset Spectral
open scoped Classical

variable {n m d c : ℕ}

/-- The negative promise at exponent d. -/
def selectedLayers (d : ℕ) (x y : Word n) : Prop :=
  let a := (univ.filter fun i => x i = true ∧ y i = true).card
  negativeLayer a ∧ a ≤ 100 * (3*(d+2))^2

private theorem encode_count (e : Fin m × Fin 3 ↪ Fin n) (x y : Cube m) :
    (univ.filter fun i => encode e x i = true ∧ encode e y i = true).card =
    matchCount x y := by
  unfold matchCount
  symm
  apply card_bij (fun i _ => e (i, x i))
  · intro i hi
    have he := (mem_filter.mp hi).2
    simp only [mem_filter, mem_univ, encode, decide_eq_true_eq, true_and]
    exact ⟨⟨i, rfl⟩, ⟨i, by rw [he]⟩⟩
  · exact fun i _ j _ h => (Prod.mk.inj (e.injective h)).1
  · intro j hj
    simp only [mem_filter, mem_univ, encode, decide_eq_true_eq, true_and] at hj
    obtain ⟨⟨i, hi⟩, ⟨l, hl⟩⟩ := hj
    obtain ⟨rfl, he⟩ := Prod.mk.inj (e.injective (hi.trans hl.symm))
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, he⟩, hi⟩

private theorem selected_test (hsize : 200*(3*(d+2))^2 ≤ m)
    (e : Fin m × Fin 3 ↪ Fin n) :
    Nonempty (SeparatorOn (disj n) (selectedLayers d) d) := by
  let D := 3*(d+2)
  change 200*D^2 ≤ m at hsize
  obtain ⟨I, iI, u, c, hu, hn, hw, h0, hcan⟩ := layer_nodes D (by unfold D; omega)
  have hm (i : I) : 2*u i ≤ m := by have := hu i; omega
  have hu' (i : I) : u i ≤ m := by have := hm i; omega
  choose L hl using fun i => layer_exists m (u i)
  let T := layerTest c L
  let pull : (Word n → Word n → ℝ) →ₗ[ℝ] (Cube m → Cube m → ℝ) :=
    { toFun := fun H x y => H (encode e x) (encode e y)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨⟨(layerAvg T).comp pull, ?_, ?_⟩⟩
  · intro a b
    exact test_rect_le (m := m) (fun x => a (encode e x)) (fun y => b (encode e y)) T
      (by positivity) (layerTest_bound (d := d) hl hcan hw fun i => (hl i).eig_bound (hm i))
  intro H hnn hy hs
  have hz (i : I) (hi : u i = 0) : 0 ≤ c i := by
    by_contra! hi'
    have h := hn i hi'
    rw [hi] at h
    rcases h with h|⟨j,hj,h⟩
    · omega
    · exact (Nat.ne_of_gt (by positivity : 0 < 400 * j^2)) h.symm
  refine layerTest_gap (L := L) (c := c) (u := u) (f := fun p => avg p (pull H)) hw h0 hz ?_ ?_ ?_
  · exact fun i => (hl i).lower (hu' i) (H := pull H)
      (fun x y _ => hnn (encode e x) (encode e y))
  · intro i hi
    apply (hl i).lower (hu' i) (H := pull H)
    intro x y hxy
    apply hy (encode e x) (encode e y)
    apply (apart_iff e x y).mp
    intro j hj
    exact (Nat.ne_of_gt (show 0 < matchCount x y from
      card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩)) (hxy.trans hi)
  · intro i hi
    apply (hl i).upper (hu' i) (H := pull H)
    intro x y hxy
    apply hs (encode e x) (encode e y)
    unfold selectedLayers
    rw [encode_count, hxy]
    exact ⟨hn i hi, hu i⟩

theorem selected_separator (hn : 5400*(d+2)^2 ≤ n) :
    Nonempty (SeparatorOn (disj n) (selectedLayers d) d) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (200*(3*(d+2))^2) × Fin 3) ≤ Fintype.card (Fin n) by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      exact le_trans (le_of_eq (by ring)) hn)
  exact selected_test le_rfl e

variable {R : Type} [Fintype R] [Nonempty R]

/-- Soundness and ambiguity are both restricted to the selected layers. -/
theorem disj_selected_patterns (hn : 5400*(d+2)^2 ≤ n)
    (A : R → Fin (2^c) → Word n → Prop) (B : R → Fin (2^c) → Word n → Prop)
    (hc : ∀ x y, disj n x y → 2/3 ≤ prob (fun r => ∃ i, A r i x ∧ B r i y))
    (hs : ∀ x y, selectedLayers d x y → prob (fun r => ∃ i, A r i x ∧ B r i y) ≤ 1/3) :
    1/4 ≤ prob (fun r =>
      let F := ambiguousOn (selectedLayers d) (A r) (B r)
      d ≤ c + 16 * (Nat.clog 2 (F.card+1)+1) * (Nat.clog 2 (n+1)+2) + 6 ∧
      d ≤ c + 2 * ((c+1) * (multiplicities F).card) + 6) := by
  obtain ⟨ψ⟩ := selected_separator hn
  exact ψ.witness_patterns A B hc hs

end Cslib.Communication.Hierarchy.AM
