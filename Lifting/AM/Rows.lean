/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.CodeReduction
public import Lifting.AM.Composition
public import Lifting.AM.Amplify
import Mathlib.Tactic.Positivity

/-!
# Applying Arthur–Merlin protocols to the coded rows

Tribes and its complement each need only a single constant-error call.
For Disjointness, Merlin guesses a row after the tape is drawn. The extra
four bits of slack in the number of rows control that adaptive choice.
-/

public section

namespace Cslib.Communication.Hierarchy.AM

variable {c s t : ℕ}

/-- Guess one disjoint row. Completeness uses only the true row and soundness
uses a union bound over every choice of row. -/
theorem empty_row_of_disj (hs : 4 ≤ s) (h : Has c (2/3) (1/(2:ℝ)^s) (disj t)) :
    Has (s+c) (2/3) (1/3) (fun x y => ¬ tribesRect (2^(s-4)) t x y) := by
  obtain ⟨R, i, j, test, ht, hy, hn⟩ := h
  let X' := Fin (2^(s-4)) → Word t
  let check (r : R) (x y : X') := ∃ k, test r (x k) (y k)
  have hc (r : R) : S 1 (s+c) (check r) := by
    let each (k : Fin (2^(s-4))) (x y : X') := test r (x k) (y k)
    have he (k) : S 1 c (each k) :=
      (ht r).pull (fun x : X' => x k) (fun y : X' => y k)
    have hcard : Fintype.card (Fin (2^(s-4))) ≤ 2^s := by
      rw [Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    exact S.merge (by decide) hcard he
  refine ⟨R, i, j, check, hc, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨k, hk⟩ := not_forall.mp hxy
    have hd : disj t (x k) (y k) := fun l h => hk ⟨l, h⟩
    exact (hy _ _ hd).trans (prob_mono fun r hr => ⟨k, hr⟩)
  · intro x y hxy
    have allHits := not_not.mp hxy
    have each (k) : prob (fun r => test r (x k) (y k)) ≤ 1/(2:ℝ)^s := by
      apply hn
      obtain ⟨l, h⟩ := allHits k
      exact fun hd => hd l h
    refine (prob_exists_le _ each).trans ?_
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    calc
      _ ≤ (2:ℝ)^(s-4) * 2^4 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hs]

/-- Repeating old rows pads both Tribes and its complement to any larger
number of rows. -/
private theorem duplicate_rows {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ∃ l : (Fin m → Word t) → (Fin n → Word t),
      ∀ x y, tribesRect m t x y ↔ tribesRect n t (l x) (l y) := by
  let : NeZero m := ⟨hm.ne'⟩
  let e := Fin.castLEEmb hmn
  have hsurj := Function.invFun_surjective e.injective
  refine ⟨fun x i => x (Function.invFun e i), ?_⟩
  intro x y
  constructor
  · exact fun h i => h _
  · intro h i
    obtain ⟨j, hj⟩ := hsurj i
    simpa only [hj] using h j

private theorem row_alternatives (hs : 4 ≤ s)
    (hc : Has c (2/3) (1/3) (tribesRect (2^s) (2^t)) ∨
      Has c (2/3) (1/3) (fun x y => ¬ tribesRect (2^s) (2^t) x y) ∨
      Has c (2/3) (1/(2:ℝ)^s) (disj (2^t))) :
    Has (s+c) (2/3) (1/3) (tribesRect (2^(s-4)) (2^t)) ∨
      Has (s+c) (2/3) (1/3) (fun x y => ¬ tribesRect (2^(s-4)) (2^t) x y) := by
  obtain ⟨l, hl⟩ := duplicate_rows (t := 2^t) (Nat.two_pow_pos (s-4))
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le s 4))
  rcases hc with h|h|h
  · exact Or.inl ((h.raiseCost (Nat.le_add_left c s)).substitution l l hl)
  · exact Or.inr ((h.raiseCost (Nat.le_add_left c s)).substitution l l
      fun x y => not_congr (hl x y))
  · exact Or.inr (empty_row_of_disj hs h)

/-- A cheap protocol for any one of the three row problems, together with
accurate short inner product tests, yields a long inner product protocol. -/
theorem tribes_step {p q r m u s t c : ℕ} (codes : GoodSquares p q)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hs : (2*p+10)*r ≤ s) (ht : p*r*2^u ≤ 2^t)
    (h : Has u (1-1/(10000*(q:ℝ))) (1/(10000*(q:ℝ))) (masked m))
    (hc : Has c (2/3) (1/3) (tribesRect (2^s) (2^t)) ∨
      Has c (2/3) (1/3) (fun x y => ¬ tribesRect (2^s) (2^t) x y) ∨
      Has c (2/3) (1/(2:ℝ)^s) (disj (2^t))) :
    Has (s+c) (3/5) (2/5) (masked (r*m)) := by
  have hs4 : 4 ≤ s := by
    have := Nat.le_mul_of_pos_right (2*p+10) hr
    omega
  rcases row_alternatives hs4 hc with ht'|ht'
  · obtain ⟨R, i, j, a, d, he⟩ := code_reduction codes hq hr hs ht h false
    refine ht'.random_pull a d ?_
    intro x y
    apply (he x y).trans
    apply prob_mono
    intro ρ hρ
    unfold masked
    cases hv : value x y <;> simp [hv] at hρ ⊢ <;> assumption
  · obtain ⟨R, i, j, a, d, he⟩ := code_reduction codes hq hr hs ht h true
    exact ht'.random_pull a d he

end Cslib.Communication.Hierarchy.AM
