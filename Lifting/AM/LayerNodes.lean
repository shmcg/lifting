/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Spectral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The intersection sizes carrying negative mass

Interpolation at one on the quadratic grid 100 i² has alternating signs
away from the origin. The only negative terms of the difference from
point evaluation at one are therefore at one and at positive 400 j².
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM.Spectral

open Finset Nodes

/-- The union of the singleton layer and the even-index quadratic layers. -/
def negativeLayer (a : ℕ) := a = 1 ∨ ∃ j : ℕ, 0 < j ∧ a = 400 * j^2

private theorem coeff_layer (D i : ℕ) (h : coeff 100 D i < 0) :
    negativeLayer (node 100 D i) := by
  have hi : i ≠ D := by rintro rfl; norm_num at h
  have hnode : 1 ≤ (node 100 D i : ℝ) := by
    exact_mod_cast (show 1 ≤ node 100 D i from
      Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
  have parity : i % 2 = D % 2 := by
    by_contra hn
    refine h.not_ge (div_nonneg_of_nonpos ?_ (sub_nonpos.mpr hnode))
    rcases Nat.even_or_odd i with h₁|h₁ <;> rcases Nat.even_or_odd D with h₂|h₂
    · rw [Nat.even_iff] at h₁ h₂
      omega
    · rw [w, w, h₁.neg_one_pow, h₂.neg_one_pow]
      exact div_nonpos_of_nonneg_of_nonpos (by positivity) (by simp)
    · rw [w, w, h₁.neg_one_pow, h₂.neg_one_pow]
      exact div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
    · obtain ⟨a,ha⟩ := h₁
      obtain ⟨b,hb⟩ := h₂
      omega
  let j := (i-D+(D-i))/2
  have he : i-D+(D-i) = 2*j := by unfold j; omega
  refine Or.inr ⟨j, by omega, ?_⟩
  rw [node, he]
  ring

private theorem norm (D : ℕ) :
    |-total 100 D| + (∑ i ∈ range (2*D+1), |coeff 100 D i|) ≤ 21/10 := by
  have h : ∑ i ∈ (range (2*D+1)).erase D, |coeff 100 D i| ≤ 1/(24:ℝ) := by
    simpa using small_off_strong (by decide : 1 ≤ 1) D
  rw [sum_erase_eq_sub (mem_range.mpr (by omega)), coeff_center, abs_one] at h
  have h' : |total 100 D| ≤ ∑ i ∈ range (2*D+1), |coeff 100 D i| :=
    abs_sum_le_sum_abs _ _
  rw [abs_neg]
  linarith

private theorem choose_step (m j : ℕ) :
    ((m.choose (j+1) : ℕ) : ℝ) * ((j:ℝ)+1) = (m.choose j : ℝ) * ((m:ℝ)-j) := by
  by_cases h : j ≤ m
  · rw [← Nat.cast_sub h]
    exact_mod_cast Nat.choose_succ_right_eq m j
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < j+1),
      Nat.choose_eq_zero_of_lt (by omega : m < j)]
    simp

private theorem vanishing_choose {I : Type} [Fintype I] (u : I → ℕ) (b : I → ℝ)
    {d : ℕ} (hm : ∀ k : ℕ, k ≤ d → ∑ i, b i * (u i:ℝ)^k = 0)
    (j k : ℕ) (hjk : j+k ≤ d) :
    ∑ i, b i * (u i:ℝ)^k * (Nat.choose (u i) j : ℝ) = 0 := by
  induction j generalizing k with
  | zero => simpa using hm k (by omega)
  | succ j ih =>
    apply mul_right_cancel₀ (by positivity : ((j:ℝ)+1) ≠ 0)
    rw [sum_mul, zero_mul]
    calc
      _ = ∑ i, (b i * (u i:ℝ)^(k+1) * (Nat.choose (u i) j : ℝ) -
          b i * (u i:ℝ)^k * (Nat.choose (u i) j : ℝ) * j) := by
        apply sum_congr rfl
        intro i _
        rw [mul_assoc, choose_step]
        ring
      _ = _ := by
        rw [sum_sub_distrib, ← sum_mul, ih (k+1) (by omega), ih k (by omega)]
        ring

/-- A signed test of total variation at most 2.1, annihilating the binomial
polynomials up to order D, with localized negative support. -/
theorem layer_nodes (D : ℕ) (hD : 1 ≤ D) :
    ∃ (I : Type) (_ : Fintype I) (u : I → ℕ) (c : I → ℝ),
      (∀ i, u i ≤ 100*D^2) ∧ (∀ i, c i < 0 → negativeLayer (u i)) ∧
      (∑ i, |c i|) ≤ 21/10 ∧ (∑ i, if u i = 0 then c i else 0) = 1 ∧
      (∀ k : ℕ, k ≤ D → ∑ i, c i * ((u i).choose k : ℝ) = 0) := by
  let I := Option (Fin (2*D+1))
  let u : I → ℕ := fun i => i.elim 1 (fun j => node 100 D j)
  let c : I → ℝ := fun i => i.elim (-total 100 D) (fun j => coeff 100 D j)
  refine ⟨I, inferInstance, u, c, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_|i)
    · exact Nat.mul_pos (by decide) (Nat.pow_pos hD)
    · have := i.isLt
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  · rintro (_|i) h
    · exact Or.inl rfl
    · exact coeff_layer D i h
  · change (∑ i : Option (Fin (2*D+1)), |c i|) ≤ _
    rw [Fintype.sum_option]
    change |-total 100 D| + (∑ i : Fin (2*D+1), |coeff 100 D i|) ≤ 21/10
    rw [Fin.sum_univ_eq_sum_range (fun i => |coeff 100 D i|)]
    exact norm D
  · change (∑ i : Option (Fin (2*D+1)), if u i = 0 then c i else 0) = _
    rw [Fintype.sum_option]
    change (if (1:ℕ) = 0 then -total 100 D else 0) +
      (∑ i : Fin (2*D+1), if node 100 D i = 0 then coeff 100 D i else 0) = 1
    rw [ite_eq_right one_ne_zero, zero_add]
    rw [Fin.sum_univ_eq_sum_range (fun i => if node 100 D i = 0 then coeff 100 D i else 0),
      sum_eq_single_of_mem D (mem_range.mpr (by omega))]
    · simp [node]
    · intro i _ hi
      exact ite_eq_right (Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))))
  · have hm (k : ℕ) (hk : k ≤ D) : ∑ i, c i * (u i:ℝ)^k = 0 := by
      change (∑ i : Option (Fin (2*D+1)), c i * (u i:ℝ)^k) = 0
      rw [Fintype.sum_option]
      simp only [u, c, Option.elim_none, Option.elim_some, Nat.cast_one, one_pow, mul_one]
      rw [Fin.sum_univ_eq_sum_range (fun i => coeff 100 D i * (node 100 D i:ℝ)^k),
        reproduce (by decide : 2 ≤ 100) D k hk, total, neg_add_cancel]
    intro k hk
    simpa using vanishing_choose u c hm k 0 (by omega)

end Cslib.Communication.Hierarchy.AM.Spectral
