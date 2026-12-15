/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lifting.Lines.Masks
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# From a lifted protocol to tests for disjointness

A selector uses a strict majority answer when one exists. At a critical
input every seed gives the unique answer. At any input where the selector
changes, at least half the seeds disagree with that answer. The same
selector works for all critical inputs and all families of blocks.
-/

public section

namespace Cslib.Communication.Lifting.Lines
open Finset
variable {ι Z : Type}

private theorem choose_answer {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (a : Ω → Z) [DecidableEq Z] :
    ∃ w, ∀ v, a w ≠ v → Fintype.card Ω ≤ 2 * (univ.filter fun u => a u ≠ v).card := by
  classical
  let B (v : Z) := univ.filter fun u => a u ≠ v
  by_cases h : ∃ v, 2 * (B v).card < Fintype.card Ω
  · obtain ⟨v,hv⟩ := h
    obtain ⟨w,hw⟩ : ∃ w, a w = v := by
      by_contra! hn
      have he : B v = univ := filter_true_of_mem (fun u _ => hn u)
      rw [he, card_univ] at hv
      omega
    refine ⟨w, fun v' hne => ?_⟩
    have hu : univ ⊆ B v ∪ B v' := by
      intro u _
      simp only [B, mem_union, mem_filter, mem_univ, true_and]
      by_cases he : a u = v
      · exact .inr (by rwa [he, ← hw])
      · exact .inl he
    have hs := (card_le_card hu).trans (card_union_le _ _)
    rw [card_univ] at hs
    change Fintype.card Ω ≤ 2 * (B v').card
    omega
  · obtain ⟨w⟩ := ‹Nonempty Ω›
    exact ⟨w, fun v _ => le_of_not_gt (fun hv => h ⟨v,hv⟩)⟩

/-- One critical word and a collection of pairwise disjoint changes
testing the chosen answer. A block is specified by the resulting word. -/
@[expose] def Sensitive {I : Type} (r : (ι → Bool) → Z → Prop) (f : (ι → Bool) → Z)
    (z : ι → Bool) (y : I → ι → Bool) : Prop :=
  (∀ a, r z a ↔ a = f z) ∧ (∀ i, f (y i) ≠ f z) ∧
    ∀ i j, i ≠ j → ∀ e, z e ≠ y i e → z e ≠ y j e → False

/-- Lower bound on critical block sensitivity in the sense of
Huynh and Nordström. The number of blocks can depend on the selector. -/
@[expose] def CbsAtLeast (r : (ι → Bool) → Z → Prop) (k : ℕ) : Prop :=
  ∀ f : (ι → Bool) → Z, (∀ z, r z (f z)) →
    ∃ (n : ℕ) (z : ι → Bool) (y : Fin n → ι → Bool), k ≤ n ∧ Sensitive r f z y

theorem cbs_of_finset {I : Type} {k : ℕ} (r : (ι → Bool) → Z → Prop)
    (f : (ι → Bool) → Z) (z : ι → Bool) (y : I → ι → Bool) (d : Finset I)
    (crit : ∀ a, r z a ↔ a = f z)
    (hc : ∀ i ∈ d, f (y i) ≠ f z)
    (sep : ∀ i ∈ d, ∀ j ∈ d, i ≠ j → ∀ e, z e ≠ y i e → z e ≠ y j e → False)
    (hk : k ≤ d.card) :
    ∃ (n : ℕ) (z : ι → Bool) (y : Fin n → ι → Bool), k ≤ n ∧ Sensitive r f z y := by
  let w := (Fintype.equivFinOfCardEq (Fintype.card_coe d)).symm
  refine ⟨d.card, z, fun i => y (w i), hk, crit, fun i => hc _ (w i).property,
    fun i j hij => sep _ (w i).property _ (w j).property ?_⟩
  exact fun h => hij (w.injective (Subtype.ext h))

variable {n : ℕ}

private noncomputable def spread (z : ι → Bool) (y : Fin n → ι → Bool)
    (x : Fin n → Bool) (e : ι) : Bool :=
  decide (∃ i, z e ≠ y i e ∧ x i = true)

private theorem spread_iff {z : ι → Bool} {y : Fin n → ι → Bool}
    (sep : ∀ i j, i ≠ j → ∀ e, z e ≠ y i e → z e ≠ y j e → False)
    (x x' : Fin n → Bool) (e : ι) :
    (spread z y x e && spread z y x' e) = true ↔
    ∃ i, z e ≠ y i e ∧ x i = true ∧ x' i = true := by
  simp only [spread, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,hi,hx⟩,j,hj,hx'⟩
    have : i = j := by_contra fun h => sep i j h e hi hj
    subst j
    exact ⟨i,hi,hx,hx'⟩
  · rintro ⟨i,hi,hx,hx'⟩
    exact ⟨⟨i,hi,hx⟩,i,hi,hx'⟩

/-- The same deterministic bit protocol gives a public-coin disjointness
test for every disjoint sensitive family at any critical input. -/
theorem tests_of_protocol [Fintype ι] [DecidableEq ι] (r : (ι → Bool) → Z → Prop)
    (q : Protocol (ι → Fin 8) (ι → BalancedTable (Fin 8)) Z)
    (hq : ∀ x y, r (fun e => decide (x e ∈ (y e).val)) (q.run x y)) :
    ∃ f : (ι → Bool) → Z, (∀ z, r z (f z)) ∧
      ∀ (n : ℕ) (z : ι → Bool) (y : Fin n → ι → Bool), Sensitive r f z y →
        ∃ p : Seed ι → Protocol (Fin n → Bool) (Fin n → Bool) Bool,
          (∀ w, (p w).depth ≤ q.depth) ∧
          (∀ x x' : Fin n → Bool, (∀ i, ¬(x i = true ∧ x' i = true)) →
            ∀ w, (p w).run x x' = true) ∧
          (∀ x x' : Fin n → Bool, (∃! i, x i = true ∧ x' i = true) →
            Fintype.card (Seed ι) ≤ 2 * (univ.filter fun w => (p w).run x x' = false).card) := by
  classical
  choose seed hm using fun z => choose_answer (onFiber q z)
  let f (z) := onFiber q z (seed z)
  refine ⟨f, fun z => fiber_valid _ _ hq z (seed z), ?_⟩
  rintro n z y ⟨crit,hc,sep⟩
  let p (w : Seed ι) :=
    ((embed q z w).comap (spread z y) (spread z y)).map (fun a => decide (a = f z))
  let act (x x' : Fin n → Bool) (e : ι) := z e ^^ (spread z y x e && spread z y x' e)
  let perm (x x' : Fin n → Bool) := reindex (spread z y x) (spread z y x')
  have run (x x' : Fin n → Bool) (w : Seed ι) :
      (p w).run x x' = decide (onFiber q (act x x') (perm x x' w) = f z) := by
    simp only [p, Protocol.run_map, Protocol.run_comap, embed_run, act, perm]
  refine ⟨p, fun w => by simp only [p, Protocol.depth_map, Protocol.depth_comap,
    embed_depth, le_refl], ?_, ?_⟩
  · intro x x' h w
    have ha : act x x' = z := by
      funext e
      have he : (spread z y x e && spread z y x' e) ≠ true := by
        intro ht
        obtain ⟨i,_,hi⟩ := (spread_iff sep x x' e).mp ht
        exact h i hi
      simp only [Bool.not_eq_true] at he
      simp only [act, he, Bool.xor_false]
    rw [run, ha, decide_eq_true_eq]
    exact (crit _).mp (fiber_valid _ _ hq _ _)
  · rintro x x' ⟨i,hi,hu⟩
    have ha : act x x' = y i := by
      funext e
      have he : (spread z y x e && spread z y x' e) = true ↔ z e ≠ y i e := by
        rw [spread_iff sep]
        exact ⟨fun ⟨j,hj,h⟩ => hu j h ▸ hj, fun h => ⟨i,h,hi⟩⟩
      unfold act
      revert he
      generalize z e = a, y i e = b, (spread z y x e && spread z y x' e) = c
      cases a <;> cases b <;> cases c <;> decide
    have hh : (univ.filter fun w => (p w).run x x' = false).card =
        (univ.filter fun w => onFiber q (y i) w ≠ f z).card := by
      rw [card_filter, card_filter]
      refine Fintype.sum_equiv (perm x x') _ _ fun w => ?_
      simp only [run, ha, decide_eq_false_iff_not]
    rw [hh]
    exact hm _ _ (hc i)

end Cslib.Communication.Lifting.Lines
