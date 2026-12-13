/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import Lifting.Hierarchy.Basic
import Lifting.Hierarchy.Hash
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Low-rank approximation of alternating rectangle formulas

Each OR is evaluated by ternary linear tests on the child bits. Reserving half the
error budget for the tests and dividing the rest between the children keeps the
number of tests at the root constant. This is important for the exponent of the
rank bound.
-/

namespace Cslib.Communication.Hierarchy

open Finset
open scoped Classical

variable {X Y : Type}

private abbrev Mat (X Y : Type) := Matrix X Y (ZMod 3)

private def ones (X Y : Type) : Mat X Y := Matrix.of fun _ _ => 1

private theorem rank_ones [Finite Y] : (ones X Y).rank ≤ 1 := by
  simpa only [ones, mul_one] using
    Matrix.rank_outer_le_one (fun _ : X => (1 : ZMod 3)) (fun _ : Y => 1)

private theorem rank_product [Finite Y] {ι : Type} (M : ι → Mat X Y)
    (R : ℕ) (h : ∀ i, (M i).rank ≤ R) (u : Finset ι) :
    (Matrix.of fun x y => ∏ i ∈ u, M i x y).rank ≤ R ^ u.card := by
  induction u using Finset.induction_on with
  | empty =>
    simpa only [ones, prod_empty, card_empty, pow_zero] using (rank_ones (X := X) (Y := Y))
  | insert i u hi ih =>
    simp only [prod_insert hi, card_insert_of_notMem hi, pow_succ']
    exact (Cslib.ForMathlib.Matrix.rank_hadamard_le (M i)
      (Matrix.of fun x y => ∏ j ∈ u, M j x y)).trans (Nat.mul_le_mul (h i) ih)

private theorem rank_linear [Finite Y] {ι : Type} [Fintype ι] (M : ι → Mat X Y)
    (R : ℕ) (h : ∀ i, (M i).rank ≤ R) (l : ι → ZMod 3) :
    (∑ i, l i • M i).rank ≤ Fintype.card ι * R := by
  refine (Matrix.rank_finset_sum_le univ fun i => l i • M i).trans ?_
  simpa only [sum_const, card_univ, smul_eq_mul] using
    (sum_le_sum (s := univ) (fun i _ => (Matrix.rank_smul_le (l i) (M i)).trans (h i)))

/-- One factor of the test is one exactly when the linear form vanishes. -/
private def zeroTest (A : Mat X Y) : Mat X Y :=
  ones X Y - Matrix.of fun x y => A x y * A x y

private theorem rank_zeroTest [Finite Y] (A : Mat X Y) :
    (zeroTest A).rank ≤ 1 + A.rank * A.rank :=
  (Matrix.rank_sub_le _ _).trans
    (Nat.add_le_add rank_ones (Cslib.ForMathlib.Matrix.rank_hadamard_le A A))

private theorem zeroTest_apply (A : Mat X Y) (x : X) (y : Y) :
    zeroTest A x y = if A x y = 0 then 1 else 0 := by
  have h : ∀ a : ZMod 3, 1 - a * a = if a = 0 then 1 else 0 := by decide
  exact h (A x y)

private theorem two_pow_succ (n : ℕ) : 1 + 2 ^ n ≤ 2 ^ (n + 1) := by
  rw [pow_succ]
  have : 0 < 2 ^ n := Nat.two_pow_pos n
  omega

/-- A family of tests approximates NOR, counting errors on the actual child matrices. -/
private theorem approximate_nor [Fintype X] [Fintype Y] {t r : ℕ}
    {ι : Type} [Fintype ι] (hc : Fintype.card ι = 2 ^ t)
    (M : ι → Mat X Y) (h : ∀ i, (M i).rank ≤ 2 ^ r) (s : ℕ) :
    ∃ B : Mat X Y, B.rank ≤ 2 ^ (s * (1 + (t + r) * 2)) ∧
      2 ^ s * (univ.filter fun p : X × Y =>
        (if ∀ i, M i p.1 p.2 = 0 then (1 : ZMod 3) else 0) ≠ B p.1 p.2).card ≤
        Fintype.card (X × Y) := by
  obtain ⟨L, hL⟩ := exists_hash (fun p : X × Y => fun i => M i p.1 p.2) s
  let A : Fin s → Mat X Y := fun j => ∑ i, L j i • M i
  let B : Mat X Y := Matrix.of fun x y => ∏ j, zeroTest (A j) x y
  refine ⟨B, ?_, ?_⟩
  · have hA (j : Fin s) : (A j).rank ≤ 2 ^ (t + r) := by
      simpa only [A, hc, pow_add] using rank_linear M (2 ^ r) h (L j)
    have hZ (j : Fin s) : (zeroTest (A j)).rank ≤ 2 ^ (1 + (t + r) * 2) := by
      refine (rank_zeroTest (A j)).trans ((Nat.add_le_add_left
        (Nat.mul_le_mul (hA j) (hA j)) 1).trans ?_)
      rw [← pow_two, ← pow_mul, Nat.add_comm 1 ((t + r) * 2)]
      exact two_pow_succ _
    simpa only [B, card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm _ s] using
      rank_product (fun j => zeroTest (A j)) _ hZ univ
  · refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hL
    rintro ⟨x, y⟩ hp
    have hbad := (mem_filter.mp hp).2
    have hA (j : Fin s) : A j x y = ∑ i, L j i * M i x y := by
      simp only [A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [B, Matrix.of_apply, zeroTest_apply, hA] at hbad
    rw [mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · by_contra! hz
      simp [hz] at hbad
    · intro j
      by_contra hj
      have hn : ¬ ∀ i, M i x y = 0 := fun hz => hj (by simp [hz])
      exact hbad ((ite_eq_right hn).trans (prod_eq_zero (mem_univ j) (ite_eq_right hj)).symm)

/-- Log-rank budget at error fraction `2⁻ᵉ`. The expression `e + k * (t + 1)`
is invariant when passing from a gate to one of its children. -/
private def budget (k t e : ℕ) : ℕ :=
  (e + 1) * (5 ^ k * (e + k * (t + 1) + 1) ^ k)

private theorem budget_succ (k t e : ℕ) :
    (e + 1) * (1 + (t + budget k t (e + 1 + t)) * 2) ≤ budget (k + 1) t e := by
  let b := e + (k + 1) * (t + 1) + 1
  have hb : e + 1 + t + k * (t + 1) + 1 = b := by
    dsimp [b]
    rw [Nat.succ_mul]
    omega
  have hb₁ : e + 1 + t + 1 ≤ b := by omega
  let D := 5 ^ k * b ^ (k + 1)
  have hD : budget k t (e + 1 + t) ≤ D := by
    unfold budget D
    rw [hb, pow_succ b, ← Nat.mul_assoc (5 ^ k), Nat.mul_comm _ b]
    exact Nat.mul_le_mul_right _ hb₁
  have hD₁ : b ≤ D := by
    calc
      b = 1 * b ^ 1 := by simp
      _ ≤ D := Nat.mul_le_mul (Nat.one_le_pow _ _ (by decide))
        (Nat.pow_le_pow_right (by omega) (by omega))
  have hD₂ : budget (k + 1) t e = (e + 1) * (5 * D) := by
    unfold budget D b
    rw [pow_succ' 5, Nat.mul_assoc 5]
  rw [hD₂]
  exact Nat.mul_le_mul_left _ (by omega)

/-- At a positive depth we return the indicator of the complement, the
input expected by the next OR. At a leaf we return the rectangle itself. -/
private noncomputable def out (k : ℕ) (f : X → Y → Prop) : Mat X Y :=
  Matrix.of fun x y => if branch k (f x y) then 1 else 0

private theorem union_bound {U : Type} [Fintype U] [DecidableEq U] {t e : ℕ}
    (bad : Fin (2 ^ t) → Finset U) (miss : Finset U)
    (hbad : ∀ i, 2 ^ (e + 1 + t) * (bad i).card ≤ Fintype.card U)
    (hmiss : 2 ^ (e + 1) * miss.card ≤ Fintype.card U) :
    2 ^ e * ((univ.biUnion bad) ∪ miss).card ≤ Fintype.card U := by
  have h : 2 ^ (e + 1) * (univ.biUnion bad).card ≤ Fintype.card U := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
    rw [← mul_assoc, ← pow_add, Nat.add_comm t]
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => hbad i)
  apply (Nat.mul_le_mul_left _ (card_union_le _ _)).trans
  rw [mul_add]
  rw [pow_succ, mul_comm (2 ^ e) 2, mul_assoc] at h hmiss
  omega

private theorem approximate [Fintype X] [Fintype Y] {k t : ℕ} {f : X → Y → Prop}
    (hf : S k t f) (e : ℕ) : ∃ B : Mat X Y,
      2 ^ e * errors (out k f) B ≤ Fintype.card (X × Y) ∧ B.rank ≤ 2 ^ budget k t e := by
  induction k generalizing f e with
  | zero =>
    refine ⟨out 0 f, by simp [errors], ?_⟩
    rw [S] at hf
    obtain ⟨a, b, hf⟩ := hf
    have hout : out 0 f = Matrix.of (fun x y =>
        (if a x then (1 : ZMod 3) else 0) * (if b y then 1 else 0)) := by
      ext x y
      by_cases ha : a x <;> by_cases hb : b y <;> simp [out, branch, hf, ha, hb]
    rw [hout]
    exact (Matrix.rank_outer_le_one _ _).trans (Nat.one_le_pow _ _ (by decide))
  | succ k ih =>
    rw [S] at hf
    obtain ⟨g, hg, hf⟩ := hf
    choose M herr hrank using fun i => ih (hg i) (e + 1 + t)
    obtain ⟨B, hB, hmiss⟩ := approximate_nor (Fintype.card_fin (2 ^ t)) M hrank (e + 1)
    refine ⟨B, ?_, hB.trans (Nat.pow_le_pow_right (by decide) (budget_succ k t e))⟩
    let bad (i : Fin (2 ^ t)) :=
      univ.filter fun p : X × Y => out k (g i) p.1 p.2 ≠ M i p.1 p.2
    have h := union_bound bad _ herr hmiss
    refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans h
    rintro ⟨x, y⟩ hxy
    by_cases hmem : (x, y) ∈ univ.biUnion bad
    · exact mem_union_left _ hmem
    apply mem_union_right
    have heq (i) : out k (g i) x y = M i x y := by
      by_contra hne
      exact hmem (mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨mem_univ _, hne⟩⟩)
    have hout : (∀ i, M i x y = 0) ↔ ¬ f x y := by
      simp only [← heq, out, Matrix.of_apply, hf, not_exists]
      exact forall_congr' fun i => by by_cases hi : branch k (g i x y) <;> simp [hi]
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    have hn := (mem_filter.mp hxy).2
    simpa only [out, Matrix.of_apply, branch, Nat.succ_ne_zero, ite_false, hout] using hn

private theorem final_budget (t k : ℕ) :
    budget k t 32 + 1 ≤ (33 * (5 ^ k * (33 + k) ^ k) + 1) * (t + 1) ^ k := by
  have h : 32 + k * (t + 1) + 1 ≤ (33 + k) * (t + 1) := by
    rw [add_mul]
    omega
  unfold budget
  rw [add_mul _ 1 ((t + 1) ^ k), one_mul]
  apply Nat.add_le_add _ (Nat.one_le_pow _ _ (by omega))
  have h' := Nat.mul_le_mul_left 33 (Nat.mul_le_mul_left (5 ^ k) (Nat.pow_le_pow_left h k))
  rw [mul_pow, ← mul_assoc (5 ^ k) ((33 + k) ^ k), ← mul_assoc 33 _ ((t + 1) ^ k)] at h'
  exact h'

/-- Quantitative probabilistic rank over the ternary field, with an error
fraction matching the Walsh rigidity input. -/
public theorem sign_approximation (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] {t : ℕ} {f : X → Y → Prop},
      S k t f → ∃ B : Matrix X Y (ZMod 3),
        2 ^ 32 * errors (sign f) B ≤ Fintype.card (X × Y) ∧ B.rank ≤ 2 ^ (C * (t + 1) ^ k) := by
  refine ⟨33 * (5 ^ k * (33 + k) ^ k) + 1, ?_⟩
  intro X Y _ _ t f hf
  obtain ⟨B, herr, hrank⟩ := approximate hf 32
  refine ⟨(2 : ZMod 3) • B - ones X Y, ?_, ?_⟩
  · refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans herr
    rintro ⟨x, y⟩ hp
    have hn := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_univ _, fun he => hn ?_⟩
    change out k f x y = B x y at he
    change sign f x y = (2 : ZMod 3) * B x y - 1
    rw [← he]
    have hk' : k ≠ 0 := by omega
    by_cases h : f x y <;> simp [sign, out, branch, hk', h]
    decide
  · refine (Matrix.rank_sub_le _ _).trans ?_
    have hB := (Matrix.rank_smul_le (2 : ZMod 3) B).trans hrank
    refine (Nat.add_le_add hB rank_ones).trans ?_
    rw [Nat.add_comm]
    exact (two_pow_succ _).trans (Nat.pow_le_pow_right (by decide) (final_budget t k))

/-- Reserve half the error allowance of the rigidity theorem for public coins.
For unions of rectangles the exponent is linear in the communication cost. -/
public theorem union_sign_approximation [Fintype X] [Fintype Y] {t : ℕ}
    {f : X → Y → Prop} (hf : S 1 t f) :
    ∃ B : Matrix X Y (ZMod 3), 2 ^ 33 * errors (sign f) B ≤ Fintype.card (X × Y) ∧
      B.rank ≤ 2 ^ (5951 * (t + 1)) := by
  obtain ⟨B, herr, hrank⟩ := approximate hf 33
  refine ⟨(2 : ZMod 3) • B - ones X Y, ?_, ?_⟩
  · refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans herr
    rintro ⟨x, y⟩ hp
    have hn := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_univ _, fun he => hn ?_⟩
    change out 1 f x y = B x y at he
    change sign f x y = (2 : ZMod 3) * B x y - 1
    rw [← he]
    by_cases h : f x y <;> simp [sign, out, branch, h]
    decide
  · refine (Matrix.rank_sub_le _ _).trans ?_
    have hB := (Matrix.rank_smul_le (2 : ZMod 3) B).trans hrank
    refine (Nat.add_le_add hB rank_ones).trans ?_
    rw [Nat.add_comm]
    refine (two_pow_succ _).trans (Nat.pow_le_pow_right (by decide) ?_)
    simp only [budget, pow_one, one_mul]
    omega

end Cslib.Communication.Hierarchy
