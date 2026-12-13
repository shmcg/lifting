/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Amplify
public import Lifting.AM.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error reduction for existential blocks

Start with constant error at most 1/6. Each round of majority of three
doubles the exponent in an error bound of the form 2⁻ᵇ/3. Merlin certifies
just two trials, so the witness length grows linearly in the exponent.
-/

public section

namespace Cslib.Communication.Hierarchy.AM

variable {X Y : Type} {t : ℕ} {f : X → Y → Prop}

private theorem prob_majority_le {R : Type} [Fintype R] [Nonempty R]
    (E : R → Prop) {e : ℝ} (h : prob E ≤ e) :
    prob (fun r : R × R × R => majority (E r.1) (E r.2.1) (E r.2.2)) ≤ 3*e^2 := by
  rw [prob_majority]
  have h₀ := prob_nonneg E
  exact (sub_le_self _ (by positivity)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h _) (by norm_num))

private theorem majority_compl (a b c : Prop) :
    ¬ majority a b c → majority (¬ a) (¬ b) (¬ c) := by
  unfold majority
  tauto

private theorem square_error {e : ℝ} (h : Has t (1-e) e f) :
    Has (t+t+2) (1-3*e^2) (3*e^2) f := by
  obtain ⟨R, i, j, g, hg, hy, hn⟩ := h
  let test (r : R × R × R) (x : X) (y : Y) :=
    majority (g r.1 x y) (g r.2.1 x y) (g r.2.2 x y)
  refine ⟨R × R × R, inferInstance, inferInstance, test,
    fun r => union_majority (hg r.1) (hg r.2.1) (hg r.2.2), ?_,
    fun x y hxy => prob_majority_le (fun r : R => g r x y) (hn x y hxy)⟩
  intro x y hxy
  have herr : prob (fun r => ¬ g r x y) ≤ e := by
    rw [prob_not]
    exact sub_le_comm.mp (hy x y hxy)
  have bound : prob (fun r => ¬ test r x y) ≤ 3*e^2 := by
    refine (prob_mono ?_).trans (prob_majority_le (fun r : R => ¬ g r x y) herr)
    exact fun r => majority_compl (g r.1 x y) (g r.2.1 x y) (g r.2.2 x y)
  rw [prob_not] at bound
  exact sub_le_comm.mp bound

private theorem amplify_doubling (n : ℕ) (h : Has t (1-1/6) (1/6) f) :
    ∃ u, u+2 ≤ 2^n*(t+2) ∧ Has u (1-(1/2)^(2^n:ℕ)/3) ((1/2)^(2^n:ℕ)/3) f := by
  induction n with
  | zero =>
    refine ⟨t, by simp, ?_⟩
    norm_num at *
    exact h
  | succ n ih =>
    obtain ⟨u, hu, hh⟩ := ih
    refine ⟨u+u+2, ?_, ?_⟩
    · rw [pow_succ', Nat.mul_assoc]
      omega
    · rw [pow_succ, pow_mul, show ((1/2:ℝ)^(2^n:ℕ))^2 / 3 =
        3*((1/2:ℝ)^(2^n:ℕ)/3)^2 by ring]
      exact square_error hh

/-- Reduce both errors to 2⁻ᵇ/3 with a linear overhead in b+1. -/
theorem amplify_bits : ∃ C : ℕ, ∀ {X Y : Type} {t : ℕ} {f : X → Y → Prop} (b : ℕ),
    Has t (2/3) (1/3) f → Has (C*(b+1)*(t+1)) (1-(1/2)^b/3) ((1/2)^b/3) f := by
  obtain ⟨C, hC⟩ := amplify_to (1/6) (by norm_num)
  refine ⟨2*(C+2), ?_⟩
  intro X Y t f b h
  let n := Nat.log 2 (b+1) + 1
  obtain ⟨u, hu, hh⟩ := amplify_doubling n (hC (h.relax (by norm_num) (by norm_num)))
  have hlow : b ≤ 2^n := le_trans (Nat.le_succ _)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hhigh : 2^n ≤ 2*(b+1) := by
    unfold n
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.succ_ne_zero _))
  have he : (1/2:ℝ)^(2^n:ℕ)/3 ≤ (1/2:ℝ)^b/3 := by
    exact div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlow) (by norm_num)
  apply (hh.relax (sub_le_sub_left he _) he).raiseCost
  calc
    u ≤ 2^n * (C*(t+1)+2) := le_trans (Nat.le_add_right _ _) hu
    _ ≤ 2*(b+1) * ((C+2)*(t+1)) := Nat.mul_le_mul hhigh (by rw [Nat.add_mul]; omega)
    _ = _ := by ring

end Cslib.Communication.Hierarchy.AM
