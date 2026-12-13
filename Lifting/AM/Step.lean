/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Trials
public import Lifting.AM.Slack
public import Lifting.AM.Code
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The block reduction for Disjointness

Merlin guesses a vector of short inner products. Pack all refutations of a
guess into one Disjointness instance, reusing the same tapes across guesses.
A correct guess needs just a union bound. A wrong guess disagrees on some
block, where independent repetitions give exponentially small survival.
-/

public section
namespace Cslib.Communication.Hierarchy.AM

open Finset
open scoped Classical

private def direct (r : ℕ) : SquareCode r r r where
  encode := id
  pos := id
  systematic := fun _ _ => rfl
  carrier := Set.univ
  zero_mem := Set.mem_univ _
  add_mem := fun _ _ => Set.mem_univ _
  mul_mem := fun _ _ => Set.mem_univ _
  distance := by
    rintro u v _ _ ⟨i, hi⟩
    exact Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩)

set_option maxHeartbeats 800000 in
theorem disj_step {m r t u v h : ℕ} (hm : 1024 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m^2)
    (hrlo : 40 * Nat.clog 2 m ≤ r) (ht : u + 40 * Nat.clog 2 m ≤ t)
    (hh : r + 40 * Nat.clog 2 m ≤ h)
    (hin : Has u (1/2) (1/(m:ℝ)^10) (masked m))
    (hout : Has v (2/3) (1/(2:ℝ)^h) (disj (2^t))) :
    Has (r+v) (1/2) (1/((r*m:ℕ):ℝ)^10) (masked (r*m)) := by
  obtain ⟨hsize, hyes, hno⟩ := slack m r t u h hm hr hrm hrlo ht hh
  obtain ⟨R, iR, jR, g, hg, gy, gn⟩ := hin
  obtain ⟨T, iT, jT, G, hG, Gy, Gn⟩ := hout
  let C := direct r
  let W := {z : Word r // C.parity z = true}
  have hw : Fintype.card W ≤ 2^r :=
    (Fintype.card_subtype_le _).trans (by simp [Word])
  let : Nonempty W := by
    refine ⟨⟨C.answers ((0,true) : Side (r*m)) (0,false), ?_⟩⟩
    rw [C.parity_answers hr]
    simp [value]
    rfl
  let : NeZero r := ⟨by omega⟩
  let : NeZero (4*r) := ⟨by omega⟩
  let U := Fin (4*r) → R
  let test (z : W) (ρ : U) (ij : Fin r × Fin (4*r)) (x y : Side (r*m)) :=
    g (ρ ij.2) (C.left ij.1 (z.val ij.1) x) (C.right ij.1 y)
  have pack (z : W) (ρ : U) := disj_pack (g := test z ρ) (n := 2^t)
    (fun ij => (hg (ρ ij.2)).pull (C.left ij.1 (z.val ij.1)) (C.right ij.1))
    (by simpa using hsize)
  choose a b hab using pack
  let E (z : W) (x y : Side (r*m)) (ρ : U) := disj (2^t) (a z ρ x) (b z ρ y)
  let V (z : W) (ω : U × T) (x y : Side (r*m)) := G ω.2 (a z ω.1 x) (b z ω.1 y)
  refine ⟨U × T, inferInstance, inferInstance, fun ω x y => ∃ z, V z ω x y,
    fun ω => S.merge (g := fun z => V z ω) (by decide) hw
      (fun z => (hG ω.2).pull (a z ω.1) (b z ω.1)), ?_, ?_⟩
  · intro x y hxy
    let z : W := ⟨C.answers x y, (C.parity_answers hr x y).trans hxy⟩
    let bad (i : Fin r) (ρ : U) := ¬ ∀ j, ¬ test z ρ (i,j) x y
    have each (i) : prob (bad i) ≤ ((4*r:ℕ):ℝ) * (1/(m:ℝ)^10) :=
      any_reject (fun u => g u (C.left i (z.val i) x) (C.right i y)) (4*r)
        (gn _ _ (fun hp => ((C.mismatch i _ x y).mp hp) rfl))
    have A : prob (fun ρ => ¬ E z x y ρ) ≤ 1/6 := by
      refine (prob_mono (F := fun ρ => ∃ i, bad i ρ) ?_).trans
        ((prob_exists_le bad each).trans (by simpa [mul_assoc] using hyes))
      intro ρ hρ
      by_contra hn
      exact hρ ((hab z ρ x y).mpr (fun ij =>
        not_not.mp (show ¬ bad ij.1 ρ from fun h => hn ⟨ij.1,h⟩) ij.2))
    have B := prob_good_le (E z x y) (fun ω : U × T => ¬ V z ω x y)
      (b := 1/3) (by norm_num) (by
        intro ρ hρ
        rw [prob_not]
        have hG' : 2/3 ≤ prob (fun u => V z (ρ,u) x y) := Gy (a z ρ x) (b z ρ y) hρ
        linarith only [hG'])
    rw [prob_not] at A B
    refine le_trans (b := prob (fun ω => V z ω x y)) ?_
      (prob_mono fun ω hω => ⟨z, hω⟩)
    linarith only [A, B]
  · intro x y hxy
    have each (z : W) : prob (fun ω => V z ω x y) ≤ (1/2:ℝ)^(4*r) + 1/(2:ℝ)^h := by
      have diff : ∃ i, C.answers x y i ≠ z.val i := by
        by_contra! he
        exact hxy (((C.parity_answers hr x y).symm.trans
          (congrArg C.parity (funext he))).trans z.property)
      obtain ⟨i, hi⟩ := diff
      let F (u : R) := g u (C.left i (z.val i) x) (C.right i y)
      have hf : 1/2 ≤ prob F := gy (C.left i (z.val i) x) (C.right i y) ((C.mismatch i (z.val i) x y).mpr hi)
      have A : prob (E z x y) ≤ (1/2:ℝ)^(4*r) := by
        refine (prob_mono (F := fun ρ : U => ∀ j, ¬ F (ρ j))
          (fun ρ hρ j => (hab z ρ x y).mp hρ (i,j))).trans ?_
        rw [prob_all (fun u => ¬ F u), prob_not]
        exact pow_le_pow_left₀ (sub_nonneg.mpr (prob_le_one F)) (by linarith only [hf]) _
      have B := prob_good_le (fun ρ => ¬ E z x y ρ) (fun ω : U × T => V z ω x y)
        (b := 1/(2:ℝ)^h) (by positivity) (fun ρ hρ => Gn (a z ρ x) (b z ρ y) hρ)
      rw [prob_not, sub_sub_cancel] at B
      exact B.trans (add_le_add_left A _)
    refine (prob_exists_le _ each).trans (le_trans ?_ hno)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by positivity)

end Cslib.Communication.Hierarchy.AM
