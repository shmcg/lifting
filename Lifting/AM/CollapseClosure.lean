/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.CollapseAmplify
public import Lifting.AM.Marginal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Closure of Arthur–Merlin protocols under existential guesses and complementation -/

public section

namespace Cslib.Communication.Hierarchy.AM

/-- Guess b bits after all public tapes have been sampled. A union bound
on the amplified error covers every adaptive choice of the witness. -/
theorem existential_block : ∃ C : ℕ, ∀ {X Y : Type} {b t : ℕ}
    {f : Fin (2^b) → X → Y → Prop},
    (∀ i, Has t (2/3) (1/3) (f i)) →
    Has (b + C*(b+1)*(t+1)) (2/3) (1/3) (fun x y => ∃ i, f i x y) := by
  obtain ⟨C, hC⟩ := amplify_bits
  refine ⟨C, ?_⟩
  intro X Y b t f h
  have hp := fun i => hC b (h i)
  unfold Has at hp
  choose R fr nr g hg hy hn using hp
  let : ∀ i, Fintype (R i) := fr
  let : ∀ i, Nonempty (R i) := nr
  let T := ∀ i, R i
  let test (r : T) (x : X) (y : Y) := ∃ i, g i (r i) x y
  refine ⟨T, inferInstance, inferInstance, test, ?_, ?_, ?_⟩
  · intro r
    exact S.merge (g := fun i => g i (r i)) (by decide)
      (Fintype.card_fin _).le (fun i => hg i (r i))
  · rintro x y ⟨i, hi⟩
    have hle : (1/2:ℝ)^b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc
      (2/3:ℝ) ≤ 1 - (1/2)^b/3 := by linarith
      _ ≤ prob (fun r => g i r x y) := hy i x y hi
      _ = prob (fun r : T => g i (r i) x y) :=
        (prob_coordinate (R := R) i (fun r => g i r x y)).symm
      _ ≤ _ := prob_mono fun r hr => ⟨i, hr⟩
  · intro x y hxy
    have each (i) : prob (fun r : T => g i (r i) x y) ≤ (1/2)^b/3 := by
      rw [prob_coordinate (R := R) i (fun r => g i r x y)]
      exact hn i x y fun hi => hxy ⟨i, hi⟩
    refine (prob_exists_le _ each).trans ?_
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc, ← mul_pow]
    norm_num

/-- A protocol for Disjointness suffices to complement any AM protocol.
The index length for Disjointness and the output cost both incur only a
constant factor overhead for amplification. -/
theorem complement : ∃ C : ℕ, ∀ {X Y : Type} {t u : ℕ} {f : X → Y → Prop},
    Has t (2/3) (1/3) f → Has u (2/3) (1/3) (disj (2^(C*(t+1)))) →
    Has (C*(u+1)) (2/3) (1/3) (fun x y => ¬ f x y) := by
  obtain ⟨C, hC⟩ := amplify_to (1/100) (by norm_num)
  refine ⟨C, ?_⟩
  intro X Y t u f h hd
  obtain ⟨R, fr, nr, g, hg, hy, hn⟩ := hC (h.relax (by norm_num) (by norm_num))
  choose a b hab using fun r => disj_of_union (hg r)
  apply Has.relax (hC (hd.random_pull a b ?_)) (by norm_num) (by norm_num)
  intro x y
  simp only [← hab, not_iff_not]
  by_cases hxy : f x y
  · simp only [hxy, true_iff]
    exact le_trans (by norm_num) (hy x y hxy)
  · simp only [hxy, false_iff, prob_not]
    linarith [hn x y hxy]

end Cslib.Communication.Hierarchy.AM
