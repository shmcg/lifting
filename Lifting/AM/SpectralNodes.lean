/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Nodes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Turning centered differences into a signed extrapolation formula

Isolate the center term, whose node is zero and whose coefficient is one.
Move the remaining terms to the other side and rescale the nodes to be
match probabilities between 100/m and 2/3.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM

open Finset Nodes

namespace Spectral

private def abscissa (D i : ℕ) := if i = D then 1 else node 200 D i

private def weight (D i : ℕ) := if i = D then total 200 D else -coeff 200 D i

private theorem weight_pow (D k : ℕ) (hk : k ≤ D) :
    ∑ i ∈ range (2*D+1), weight D i * (abscissa D i : ℝ)^k = (0:ℝ)^k := by
  have hD : D ∈ range (2*D+1) := mem_range.mpr (by omega)
  rw [← add_sum_erase _ _ hD]
  have hh : ∑ i ∈ (range (2*D+1)).erase D, weight D i * (abscissa D i : ℝ)^k =
      -∑ i ∈ (range (2*D+1)).erase D, coeff 200 D i * (node 200 D i : ℝ)^k := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by simp [weight, abscissa, (mem_erase.mp hi).1]
  rw [hh, sum_erase_eq_sub hD, reproduce (by decide : 2 ≤ 200) D k hk]
  simp [weight, abscissa, total, show node 200 D D = 0 by simp [node]]

private theorem weight_norm (D : ℕ) :
    ∑ i ∈ range (2*D+1), |weight D i| ≤ 11/10 := by
  have hD : D ∈ range (2*D+1) := mem_range.mpr (by omega)
  rw [← add_sum_erase _ _ hD]
  have hh : ∑ i ∈ (range (2*D+1)).erase D, |weight D i| =
      ∑ i ∈ (range (2*D+1)).erase D, |coeff 200 D i| := by
    exact sum_congr rfl fun i hi => by simp [weight, (mem_erase.mp hi).1]
  rw [hh, show weight D D = total 200 D by simp [weight]]
  have ht : |total 200 D| ≤ 1/(12*(2:ℝ)) + 1 := by
    have hb : |total 200 D - 1| ≤ 1 / (12 * (2:ℝ)) := by
      simpa using total_near (by decide : 1 ≤ 2) D
    simpa using (abs_sub_le (total 200 D) 1 0).trans
      (add_le_add hb (by norm_num : |(1:ℝ) - 0| ≤ 1))
  have ho : ∑ i ∈ (range (2*D+1)).erase D, |coeff 200 D i| ≤ 1/(12*(2:ℝ)) := by
    simpa using small_off (by decide : 1 ≤ 2) D
  linarith

private theorem abscissa_range {m D i : ℕ} (hm : 100000*(D+1)^2 ≤ m)
    (hi : i < 2*D+1) :
    let p := (abscissa D i : ℝ) * (100/m)
    0 ≤ p ∧ p ≤ 2/3 ∧ 100 ≤ p * (m:ℝ) := by
  have hm0 : 0 < (m : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by positivity) hm
  have hlo : 1 ≤ abscissa D i := by
    unfold abscissa node
    split
    · exact le_rfl
    · exact Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have hhi : abscissa D i ≤ 200 * (D+1)^2 := by
    unfold abscissa node
    split
    · exact Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos D))
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hhi' : (abscissa D i : ℝ) * 100 ≤ 2/3 * (m:ℝ) := by
    have ha : (abscissa D i : ℝ) ≤ 200*((D:ℝ)+1)^2 := by exact_mod_cast hhi
    have hb : 100000*((D:ℝ)+1)^2 ≤ (m:ℝ) := by exact_mod_cast hm
    linarith [sq_nonneg ((D:ℝ)+1)]
  dsimp
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← mul_div_assoc]
    exact (div_le_iff₀ hm0).mpr hhi'
  · rw [mul_assoc, div_mul_cancel₀ _ hm0.ne']
    have ha : 1 ≤ (abscissa D i : ℝ) := by exact_mod_cast hlo
    linarith

end Spectral

open Spectral in
/-- A signed formula at positive probabilities reproducing the first D
moments of zero, with total variation at most 11/10. -/
theorem exists_signed_nodes (m D : ℕ) (hm : 100000*(D+1)^2 ≤ m) :
    ∃ (I : Type) (_ : Fintype I) (p a : I → ℝ),
      (∀ i, 0 ≤ p i ∧ p i ≤ 2/3 ∧ 100 ≤ p i * (m:ℝ)) ∧
      (∑ i, |a i|) ≤ 11/10 ∧ (∀ k : ℕ, k ≤ D → ∑ i, a i * (p i)^k = (0:ℝ)^k) := by
  refine ⟨Fin (2*D+1), inferInstance, fun i => (abscissa D i : ℝ) * (100/m),
    fun i => weight D i, fun i => abscissa_range hm i.isLt, ?_, ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun i => |weight D i|)]
    exact weight_norm D
  intro k hk
  dsimp only
  simp_rw [mul_pow, ← mul_assoc]
  rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun i => weight D i * (abscissa D i : ℝ)^k),
    weight_pow D k hk, ← mul_pow, zero_mul]

end Cslib.Communication.Hierarchy.AM
