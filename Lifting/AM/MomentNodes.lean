/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Nodes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A small signed measure matching the moments of a point at one -/

public section
namespace Cslib.Communication.Hierarchy.AM
open Nodes Finset

theorem moment_nodes (n D : ℕ) (hn : 1 ≤ n) :
    ∃ (I : Type) (_ : Fintype I) (u : I → ℕ) (b : I → ℝ),
      (∀ i, Even (u i) ∧ u i ≤ 100*n*D^2) ∧
      (∑ i, if u i ≠ 0 then |b i| else 0) ≤ 1/(10*(n:ℝ)) ∧
      (∀ i, u i = 0 → 0 ≤ b i) ∧
      (∀ k : ℕ, k ≤ D → ∑ i, b i * (u i:ℝ)^k = 1) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have htotal : 11/12 ≤ total (100*n) D := by
    have h := (abs_le.mp (total_near hn D)).1
    have h' : 1/(12*(n:ℝ)) ≤ 1/12 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hp : 0 < total (100*n) D := by linarith
  let u := node (100*n) D
  let b := fun i => coeff (100*n) D i / total (100*n) D
  refine ⟨Fin (2*D+1), inferInstance, fun i => u i.val, fun i => b i.val, ?_, ?_, ?_, ?_⟩
  · intro i
    have h := i.isLt
    exact ⟨((show Even (100:ℕ) from ⟨50, rfl⟩).mul_right _).mul_right _,
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : i.val-D+(D-i.val) ≤ D) _)⟩
  · rw [Fin.sum_univ_eq_sum_range (fun i => if u i ≠ 0 then |b i| else 0)]
    have hcenter : u D = 0 := by simp [u, node]
    rw [← add_sum_erase _ _ (mem_range.mpr (by omega : D < 2*D+1))]
    simp only [hcenter, ne_eq, not_true_eq_false, ite_false, zero_add]
    calc
      _ ≤ ∑ i ∈ (range (2*D+1)).erase D, |b i| := by
        refine sum_le_sum fun i _ => ?_
        split <;> simp
      _ = (∑ i ∈ (range (2*D+1)).erase D, |coeff (100*n) D i|) / total (100*n) D := by
        simp only [b, abs_div, abs_of_pos hp]
        simp only [div_eq_mul_inv, sum_mul]
      _ ≤ 1/(12*(n:ℝ)) / (11/12) :=
        div_le_div₀ (by positivity) (small_off hn D) (by norm_num) htotal
      _ ≤ 1/(10*(n:ℝ)) := by field_simp; norm_num
  · intro i hi
    have he : i.val = D := by
      by_contra h
      have hpos : 0 < u i.val := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      exact hpos.ne' hi
    simp only [b, he, coeff_center]
    positivity
  · intro k hk
    rw [Fin.sum_univ_eq_sum_range (fun i => b i * (u i:ℝ)^k)]
    simp only [u, b, div_mul_eq_mul_div]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [reproduce (by omega : 2 ≤ 100*n) D k hk]
    exact mul_inv_cancel₀ hp.ne'

end Cslib.Communication.Hierarchy.AM
