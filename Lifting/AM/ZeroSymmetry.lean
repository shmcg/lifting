/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.ZeroPull
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Positivity

/-!
# Inclusion probabilities under a uniform permutation

Double counting the pairs of a permutation and a contained set of labels
reduces every inclusion marginal to a ratio of binomial coefficients.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM.Marginals

open Finset

variable {K : ℕ}

private theorem sum_include_congr (U V S : Finset (Fin K)) (h : V.card = U.card) :
    (∑ σ : Equiv.Perm (Fin K), includeAll U (pull σ S)) =
      ∑ σ : Equiv.Perm (Fin K), includeAll V (pull σ S) := by
  let e : V ≃ U := Fintype.equivOfCardEq (by simpa using h)
  let τ : Equiv.Perm (Fin K) := e.extendSubtype
  have hτ (i : Fin K) : τ i ∈ U ↔ i ∈ V := by
    exact ⟨fun hi => by_contra fun hn => e.extendSubtype_not_mem i hn hi,
      fun hi => e.extendSubtype_mem i hi⟩
  apply Fintype.sum_equiv (Equiv.mulRight τ)
  intro σ
  have hs : U ⊆ pull σ S ↔ V ⊆ pull (σ * τ) S := by
    constructor
    · intro hu i hi
      simpa using hu ((hτ i).mpr hi)
    · intro hv i hi
      have hi' : τ.symm i ∈ V := (hτ _).mp (by simpa using hi)
      simpa using hv hi'
  change includeAll U (pull σ S) = includeAll V (pull (σ * τ) S)
  simp only [includeAll, hs]

private theorem sum_include_subsets (j : ℕ) (T : Finset (Fin K)) :
    ∑ V ∈ powersetCard j univ, includeAll V T = (T.card.choose j : ℝ) := by
  have h : (powersetCard j univ).filter (fun V => V ⊆ T) = powersetCard j T := by
    ext V
    simp [mem_powersetCard, and_comm]
  unfold includeAll
  rw [← sum_filter, h, sum_const, nsmul_eq_mul, mul_one, card_powersetCard]

/-- Each fixed query of size j is contained with probability (|S| choose j)/(K choose j). -/
theorem avg_include (U S : Finset (Fin K)) :
    (∑ σ : Equiv.Perm (Fin K), includeAll U (pull σ S)) /
      (Fintype.card (Equiv.Perm (Fin K)) : ℝ) =
      (S.card.choose U.card : ℝ) / (K.choose U.card : ℝ) := by
  have hUK : U.card ≤ K := by simpa using U.card_le_univ
  have hK : 0 < K.choose U.card := Nat.choose_pos hUK
  rw [div_eq_div_iff (by positivity) (by positivity), mul_comm,
    mul_comm (S.card.choose U.card : ℝ)]
  calc
    _ = ∑ _V ∈ powersetCard U.card (univ : Finset (Fin K)),
          ∑ σ : Equiv.Perm (Fin K), includeAll U (pull σ S) := by
            rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
    _ = ∑ V ∈ powersetCard U.card univ,
          ∑ σ : Equiv.Perm (Fin K), includeAll V (pull σ S) := by
            apply sum_congr rfl
            exact fun V hV => sum_include_congr U V S (mem_powersetCard.mp hV).2
    _ = _ := by
      rw [sum_comm]
      simp [sum_include_subsets]

private theorem choose_bound {m j : ℕ} (h : 8 * m ≤ K) :
    8 ^ j * m.choose j ≤ K.choose j := by
  have aux (i : ℕ) : 8 ^ i * m.descFactorial i ≤ K.descFactorial i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ', mul_mul_mul_comm]
      exact Nat.mul_le_mul (by omega) ih
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos j)
  rw [mul_left_comm, ← Nat.descFactorial_eq_factorial_mul_choose,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  exact aux j

/-- Uniformly sampling a set of size at most K/8 suppresses all high-order inclusions. -/
theorem choose_ratio_le {m j : ℕ} (h : 8 * m ≤ K) :
    (m.choose j : ℝ) / (K.choose j : ℝ) ≤ 1 / (8 : ℝ) ^ j := by
  by_cases hj : j ≤ K
  · have hk : 0 < K.choose j := Nat.choose_pos hj
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast choose_bound (j := j) h
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hj), Nat.cast_zero, div_zero]
    positivity

end Cslib.Communication.Hierarchy.AM.Marginals
