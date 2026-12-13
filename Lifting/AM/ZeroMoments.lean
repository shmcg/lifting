/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.ZeroDraw
import Lifting.AM.MomentNodes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Interpolated count laws

At positive intersection size we replace the point mass at one in the
coordinate experiment by a signed measure matching its first moments.
The mass at the common coordinate cancels all negative coefficients.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM.Marginals

open Finset
open scoped Classical

private theorem choose_step (m j : ℕ) :
    ((m.choose (j+1) : ℕ) : ℝ) * ((j:ℝ)+1) = (m.choose j : ℝ) * ((m:ℝ)-j) := by
  by_cases h : j ≤ m
  · rw [← Nat.cast_sub h]
    exact_mod_cast Nat.choose_succ_right_eq m j
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < j+1),
      Nat.choose_eq_zero_of_lt (by omega : m < j)]
    simp

private theorem weighted_choose {I : Type} [Fintype I] (u : I → ℕ) (b : I → ℝ)
    {d : ℕ} (hm : ∀ k : ℕ, k ≤ d → ∑ i, b i * (u i:ℝ)^k = 1)
    (j k : ℕ) (hjk : j+k ≤ d) :
    ∑ i, b i * (u i:ℝ)^k * (Nat.choose (u i) j : ℝ) = (Nat.choose 1 j : ℝ) := by
  induction j generalizing k with
  | zero => simpa using hm k (by omega)
  | succ j ih =>
    apply mul_right_cancel₀ (by positivity : ((j:ℝ)+1) ≠ 0)
    rw [sum_mul, choose_step]
    calc
      _ = ∑ i, (b i * (u i:ℝ)^(k+1) * (Nat.choose (u i) j : ℝ) -
          b i * (u i:ℝ)^k * (Nat.choose (u i) j : ℝ) * j) := by
        apply sum_congr rfl
        intro i _
        rw [mul_assoc, choose_step]
        ring
      _ = _ := by
        rw [sum_sub_distrib, ← sum_mul, ih (k+1) (by omega), ih k (by omega), Nat.cast_one]
        ring

/-- The modified count at fixed overlap is a probability law. -/
structure CountLaw (n d a : ℕ) (P : Draw ℕ) (Q : Draw ℕ) : Prop where
  bound : ∀ i, Q.out i ≤ 100*n*d^2
  yes : a = 0 → ∀ i, Q.out i = 1
  even : a ≠ 0 → ∀ i, Even (Q.out i)
  rare : a ≠ 0 → Q.mean (fun m => if m ≠ 0 then 1 else 0) < 1/3
  matchChoose : ∀ j, j ≤ d → Q.mean (fun m => (m.choose j:ℝ)) =
    (1-(a:ℝ)/n) * (Nat.choose 1 j:ℝ) + ((a:ℝ)/n) * P.mean (fun m => (m.choose j:ℝ))

private theorem law_of_weights {I : Type} [Fintype I] (u : I → ℕ) (b p : I → ℝ)
    {n d : ℕ} (hn : 1 ≤ n) (hd : n ≤ d)
    (hu : ∀ i, Even (u i) ∧ u i ≤ 100*n*d^2)
    (hm : ∀ k : ℕ, k ≤ d → ∑ i, b i * (u i:ℝ)^k = 1)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hpb : ∀ i, (n:ℝ) * (-b i) ≤ p i)
    (hr : ∑ i, (if u i ≠ 0 then |b i| + p i else 0) ≤ (1:ℝ)/5) :
    ∃ P : Draw ℕ, (∀ i, P.out i ≤ 100*n*d^2) ∧
      ∀ a : ℕ, a ≤ n → ∃ Q : Draw ℕ, CountLaw n d a P Q := by
  let P : Draw ℕ := { Ω := I, out := u, mass := p, nonneg := hp, total := ht }
  refine ⟨P, fun i => (hu i).2, ?_⟩
  intro a ha
  by_cases ha0 : a = 0
  · subst a
    have hd' : 1 ≤ d := by omega
    refine ⟨P.map (fun _ => 1), fun _ => ?_, fun _ _ => rfl, by simp, by simp, ?_⟩
    · change 1 ≤ 100*n*d^2
      exact Nat.succ_le_of_lt (by positivity)
    · intro j _
      rw [Draw.mean_map, Draw.mean_const]
      simp
  have hn' : (0:ℝ) < n := by positivity
  let t := (a:ℝ)/n
  have ht0 : 0 ≤ t := by unfold t; positivity
  have ht1 : t ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast ha)
  have htn : t * n = a := div_mul_cancel₀ _ hn'.ne'
  let q := fun i => (1-t)*b i+t*p i
  have hq : ∀ i, 0 ≤ q i := by
    intro i
    unfold q
    by_cases hb : 0 ≤ b i
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hb) (mul_nonneg ht0 (hp i))
    have hal : 1 ≤ (a:ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
    have h := mul_le_mul_of_nonneg_left (hpb i) ht0
    rw [← mul_assoc, htn] at h
    nlinarith
  have hb : ∑ i, b i = 1 := by simpa using hm 0 (Nat.zero_le _)
  have hqt : ∑ i, q i = 1 := by
    simp only [q, sum_add_distrib, ← mul_sum, ht, hb]
    ring
  let Q : Draw ℕ := { Ω := I, out := u, mass := q, nonneg := hq, total := hqt }
  refine ⟨Q, fun i => (hu i).2, fun h => (ha0 h).elim, fun _ i => (hu i).1, ?_, ?_⟩
  · intro _
    change (∑ i, q i * (if u i ≠ 0 then 1 else 0)) < _
    refine lt_of_le_of_lt (le_trans (sum_le_sum ?_) hr) (by norm_num)
    intro i _
    by_cases h : u i ≠ 0
    · simp only [ite_eq_left h, mul_one, q]
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr ht1)).trans
          (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
      · exact mul_le_of_le_one_left (hp _) ht1
    · simp [h]
  · intro j hj
    change (∑ i, q i * (Nat.choose (u i) j:ℝ)) = (1-t) * (Nat.choose 1 j:ℝ) +
        t * ∑ i, p i * (Nat.choose (u i) j:ℝ)
    have he : ∑ i, b i * (Nat.choose (u i) j:ℝ) = (Nat.choose 1 j:ℝ) := by
      simpa using weighted_choose u b hm j 0 (by omega)
    simp only [q, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, he]

/-- One common counting law for the actual experiment, together with a
modified law for every possible intersection size. -/
theorem count_laws {n d : ℕ} (hn : 1 ≤ n) (hd : n ≤ d) :
    ∃ P : Draw ℕ, (∀ i, P.out i ≤ 100*n*d^2) ∧
      ∀ a : ℕ, a ≤ n → ∃ Q : Draw ℕ, CountLaw n d a P Q := by
  obtain ⟨I, _, u, b, hu, hb, hz, hm⟩ := moment_nodes n d hn
  let p : I → ℝ := fun i => (n:ℝ) * max (-b i) 0
  have hp : ∀ i, 0 ≤ p i := fun i => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by positivity
  have hpp : (∑ i, p i) ≤ (1:ℝ)/10 := by
    calc
      _ ≤ ∑ i, (n:ℝ) * (if u i ≠ 0 then |b i| else 0) := by
        apply sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ hn0.le
        by_cases h : u i = 0
        · simp [h, hz i h]
        · simp only [ite_eq_left h]
          exact max_le (neg_le_abs _) (abs_nonneg _)
      _ ≤ (n:ℝ) * (1/(10*(n:ℝ))) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hb hn0.le
      _ = 1/10 := by field_simp
  let u' : Option I → ℕ := fun i => i.elim 0 u
  let b' : Option I → ℝ := fun i => i.elim 0 b
  let p' : Option I → ℝ := fun i => i.elim (1-∑ t, p t) p
  refine law_of_weights u' b' p' hn hd ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_|i)
    · simp [u']
    · exact hu i
  · intro k hk
    simp [Fintype.sum_option, u', b', hm k hk]
  · rintro (_|i)
    · change 0 ≤ 1-∑ i, p i
      linarith
    · exact hp i
  · simp [Fintype.sum_option, p']
  · rintro (_|i)
    · change (n:ℝ) * (-0) ≤ 1-∑ i, p i
      linarith
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hn0.le
  · simp only [Fintype.sum_option, u', b', p', Option.elim_none, Option.elim_some,
      ne_eq, not_true_eq_false, ite_false, zero_add]
    calc
      _ ≤ ∑ i, ((if u i ≠ 0 then |b i| else 0) + p i) := by
        apply sum_le_sum
        intro i _
        by_cases h : u i = 0 <;> simp [h, hp]
      _ ≤ 1/5 := by
        rw [sum_add_distrib]
        have h : 1/(10*(n:ℝ)) ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith

end Cslib.Communication.Hierarchy.AM.Marginals
