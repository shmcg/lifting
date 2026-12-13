/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.ZeroActual
public import Lifting.AM.ZeroMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local sampling of label sets from the modified counts -/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM.Marginals

open Finset
open scoped Classical

variable {n d K : ℕ}

private theorem sample (Q : Draw ℕ) (hQ : ∀ i, 8 * Q.out i ≤ K) :
    ∃ R : Draw (Finset (Fin K)),
      (∀ i, ∃ j, (R.out i).card = Q.out j) ∧
      R.mean (fun S => if S.Nonempty then 1 else 0) =
        Q.mean (fun m => if m ≠ 0 then 1 else 0) ∧
      (∀ U, R.mean (includeAll U) =
        Q.mean (fun m => (m.choose U.card:ℝ)) / (K.choose U.card:ℝ)) ∧
      ∀ U, 0 ≤ R.mean (includeAll U) ∧ R.mean (includeAll U) ≤ 1/(8:ℝ)^U.card := by
  let D := Draw.uniform (Equiv.Perm (Fin K))
  let R := (Q.prod D).map (fun t => pull t.2 (initial t.1))
  have hle : ∀ i, Q.out i ≤ K := fun i => by have := hQ i; omega
  have he (U : Finset (Fin K)) : R.mean (includeAll U) =
      Q.mean (fun m => (m.choose U.card:ℝ)) / (K.choose U.card:ℝ) := by
    simp only [R, D, Draw.mean_map, Draw.mean_prod, Draw.mean_uniform, avg_include]
    rw [← Draw.mean_div]
    apply Q.mean_congr
    intro i
    rw [card_initial (hle i)]
  refine ⟨R, ?_, ?_, he, ?_⟩
  · intro i
    change (∃ j, (pull (D.out i.2) (initial (Q.out i.1))).card = Q.out j)
    exact ⟨i.1, (card_pull _ _).trans (card_initial (hle i.1))⟩
  · rw [Draw.mean_map, Draw.mean_prod]
    apply Q.mean_congr
    intro i
    simp only [← card_pos, card_pull, card_initial (hle i), Nat.pos_iff_ne_zero]
    exact D.mean_const _
  · intro U
    rw [he, ← Draw.mean_div]
    refine ⟨?_, Q.mean_le _ (fun i => choose_ratio_le (hQ i))⟩
    exact sum_nonneg fun i _ => mul_nonneg (Q.nonneg i) (by positivity)

/-- Sample locally at each input. A single rectangle distribution realizes
all inclusion probabilities of orders at most d. Every order also has a
geometric upper bound. -/
theorem local_draws (hn : 1 ≤ n) (hd : n ≤ d) (hk : 800*n*d^2 ≤ K) :
    ∃ (R : Word n → Word n → Draw (Finset (Fin K))) (G : Draw (Family n K)),
      (∀ x y, disj n x y → ∀ i, ((R x y).out i).card = 1) ∧
      (∀ x y, ¬disj n x y → ∀ i, Even ((R x y).out i).card) ∧
      (∀ x y, ¬disj n x y → (R x y).mean (fun S => if S.Nonempty then 1 else 0) < 1/3) ∧
      (∀ x y (U : Finset (Fin K)), U.card ≤ d → (R x y).mean (includeAll U) =
        G.mean (fun g => includeAll U (labels g.1 g.2 x y))) ∧
      ∀ x y U, 0 ≤ (R x y).mean (includeAll U) ∧
        (R x y).mean (includeAll U) ≤ 1/(8:ℝ)^U.card := by
  have h8 : 8*(100*n*d^2) ≤ K := by convert hk using 1; ring
  have h1 : 1 ≤ 100*n*d^2 := by
    have : 0 < d := by omega
    exact Nat.succ_le_of_lt (by positivity)
  obtain ⟨P, hp, hq⟩ := count_laws hn hd
  obtain ⟨G, hg⟩ := actual hn P (K := K) (fun i => by have := hp i; omega)
  choose Q hQ using fun (x y : Word n) => hq _ (overlap_le x y)
  choose R hR using fun x y => sample (K := K) (Q x y)
    (fun i => (Nat.mul_le_mul_left 8 ((hQ x y).bound i)).trans h8)
  refine ⟨R, G, ?_, ?_, ?_, ?_, fun x y => (hR x y).2.2.2⟩
  · intro x y h i
    obtain ⟨j, hj⟩ := (hR x y).1 i
    exact hj.trans ((hQ x y).yes ((overlap_zero _ _).mpr h) j)
  · intro x y h i
    obtain ⟨j, hj⟩ := (hR x y).1 i
    rw [hj]
    exact (hQ x y).even (mt (overlap_zero _ _).mp h) j
  · intro x y h
    rw [(hR x y).2.1]
    exact (hQ x y).rare (mt (overlap_zero _ _).mp h)
  · intro x y U hu
    rw [(hR x y).2.2.1 U, (hQ x y).matchChoose U.card hu, hg]

end Cslib.Communication.Hierarchy.AM.Marginals
