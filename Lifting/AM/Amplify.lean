/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Probability
public import Lifting.AM.AmplifyFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Error reduction with free public randomness

Independent triples and majority send an error probability p to
3p² − 2p³. This is at most 22p/25 for p ≤ 2/5, so any fixed target
error is attainable with a constant factor increase in cost.
-/

public section

namespace Cslib.Communication.Hierarchy.AM

open Finset
open scoped Classical

variable {R : Type} [Fintype R] [Nonempty R] {X Y : Type} {t : ℕ} {f : X → Y → Prop}

omit [Nonempty R] in
private theorem prob_union_disjoint (E F : R → Prop) (hd : ∀ r, E r → F r → False) :
    prob (fun r => E r ∨ F r) = prob E + prob F := by
  have h : Disjoint (univ.filter E) (univ.filter F) :=
    disjoint_left.mpr fun r he hf => hd r (mem_filter.mp he).2 (mem_filter.mp hf).2
  unfold prob
  have hu : @filter R (fun r => E r ∨ F r) (fun _ => Classical.propDecidable _) univ = univ.filter E ∪ univ.filter F := by
    ext r
    simp
  rw [hu, card_union_of_disjoint h, Nat.cast_add, add_div]

private theorem prob_pair (E : R → Prop) :
    prob (fun r : R × R => E r.1 ∨ E r.2) = 1 - (1 - prob E) * (1 - prob E) := by
  have he := prob_not (fun r : R × R => E r.1 ∨ E r.2)
  simp only [not_or] at he
  rw [prob_and (fun r => ¬ E r) (fun r => ¬ E r), prob_not] at he
  linarith

theorem prob_majority (E : R → Prop) :
    prob (fun r : R × R × R => majority (E r.1) (E r.2.1) (E r.2.2)) =
      3 * (prob E)^2 - 2 * (prob E)^3 := by
  let g (r : R × R) := E r.1 ∨ E r.2
  let h (r : R × R) := E r.1 ∧ E r.2
  let a (r : R × R × R) := E r.1 ∧ g r.2
  let b (r : R × R × R) := ¬ E r.1 ∧ h r.2
  have H : (fun r : R × R × R => majority (E r.1) (E r.2.1) (E r.2.2)) =
      fun r => a r ∨ b r := by
    funext r
    simp only [a, b, g, h, majority]
    apply propext
    tauto
  rw [H, prob_union_disjoint a b (fun _ ha hb => hb.1 ha.1)]
  change prob (fun r : R × R × R => E r.1 ∧ g r.2) +
    prob (fun r : R × R × R => ¬ E r.1 ∧ h r.2) = _
  rw [prob_and E g, prob_and (fun r => ¬ E r) h, prob_not]
  unfold g h
  rw [prob_pair E, prob_and E E]
  ring

private theorem majority_error {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 2/5) :
    3*p^2 - 2*p^3 ≤ 22/25 * p := by
  have h' : 0 ≤ 11/5 - 2*p := by linarith
  linarith [mul_nonneg hp (mul_nonneg (sub_nonneg.mpr h) h')]

private theorem majority_step {e : ℝ} (he : e ≤ 2/5) (hf : Has t (1-e) e f) :
    Has (t+t+2) (1-22/25*e) (22/25*e) f := by
  obtain ⟨R, i, j, g, hg, hyes, hno⟩ := hf
  refine ⟨R × R × R, inferInstance, inferInstance,
    fun r x y => majority (g r.1 x y) (g r.2.1 x y) (g r.2.2 x y),
    fun r => union_majority (hg _) (hg _) (hg _), ?_, ?_⟩
  · intro x y hxy
    let E := fun r : R => g r x y
    rw [prob_majority E]
    have hs : 1 - prob E ≤ e := sub_le_comm.mp (hyes x y hxy)
    have hu := majority_error (sub_nonneg.mpr (prob_le_one E)) (hs.trans he)
    linarith
  · intro x y hxy
    let E := fun r : R => g r x y
    rw [prob_majority E]
    have hs : prob E ≤ e := hno x y hxy
    linarith [majority_error (prob_nonneg E) (hs.trans he)]

private theorem amplify_rounds (n : ℕ) (hf : Has t (3/5) (2/5) f) :
    ∃ b, b+1 ≤ 3^n * (t+1) ∧ Has b (1-(22/25)^n*(2/5)) ((22/25)^n*(2/5)) f := by
  induction n with
  | zero =>
    refine ⟨t, by simp, ?_⟩
    norm_num
    norm_num at hf
    exact hf
  | succ n ih =>
    obtain ⟨b, hb, h⟩ := ih
    have hle : (22/25:ℝ)^n * (2/5) ≤ 2/5 :=
      mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    refine ⟨b+b+2, ?_, ?_⟩
    · rw [pow_succ', Nat.mul_assoc]
      omega
    · rw [pow_succ', mul_assoc]
      exact majority_step hle h

/-- Constant factor error reduction for all finite public coin protocols. -/
theorem amplify_to (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℕ, ∀ {X Y : Type} {t : ℕ} {f : X → Y → Prop},
      Has t (3/5) (2/5) f → Has (C*(t+1)) (1-δ) δ f := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (22/25:ℝ) < 1)
  have hle : (22/25:ℝ)^n * (2/5) ≤ δ :=
    (mul_le_of_le_one_right (by positivity) (by norm_num : (2/5:ℝ) ≤ 1)).trans hn.le
  refine ⟨3^n, ?_⟩
  intro X Y t f hf
  obtain ⟨b, hb, R, i, j, g, hg, hyes, hno⟩ := amplify_rounds n hf
  exact ⟨R, i, j, g, fun r => (hg r).mono (by omega),
    fun x y h => (sub_le_sub_left hle _).trans (hyes x y h),
    fun x y h => (hno x y h).trans hle⟩

/-- Error sufficient to use the rank approximation and Walsh rigidity together. -/
theorem amplify : ∃ C : ℕ, ∀ {X Y : Type} {t : ℕ} {f : X → Y → Prop},
    Has t (3/5) (2/5) f → Has (C*(t+1)) (1-1/2^33) (1/2^33) f :=
  amplify_to _ (by positivity)

/-- An OR of two independent samples suffices at high soundness. -/
theorem Has.boost_half (h : Has t (1/2) (1/16) f) :
    Has (t+1) (3/5) (2/5) f := by
  obtain ⟨R, i, j, g, hg, hyes, hno⟩ := h
  refine ⟨R × R, inferInstance, inferInstance, fun r x y => g r.1 x y ∨ g r.2 x y,
    fun r => union_or (hg _) (hg _), ?_, ?_⟩
  · intro x y hxy
    let E := fun r : R => g r x y
    rw [prob_pair E]
    have hs : 1/2 ≤ prob E := hyes x y hxy
    nlinarith [prob_le_one E]
  · intro x y hxy
    let E := fun r : R => g r x y
    rw [prob_pair E]
    have hs : prob E ≤ 1/16 := hno x y hxy
    nlinarith [sq_nonneg (prob E)]

section

variable {X Y U V : Type} {f : X → Y → Prop} {g : U → V → Prop} {a b : ℝ} {c s t : ℕ}

theorem Has.raiseCost (h : Has c a b f) (hle : c ≤ t) : Has t a b f := by
  obtain ⟨R, i, j, test, ht, hy, hn⟩ := h
  exact ⟨R, i, j, test, fun r => (ht r).mono hle, hy, hn⟩

theorem Has.substitution (h : Has c a b g) (l : X → U) (d : Y → V)
    (he : ∀ x y, f x y ↔ g (l x) (d y)) : Has c a b f := by
  obtain ⟨R, i, j, test, ht, hy, hn⟩ := h
  let check (r : R) (x : X) (y : Y) := test r (l x) (d y)
  have hc (r : R) : S 1 c (check r) := (ht r).pull l d
  exact ⟨R, i, j, check, hc, fun x y p => hy (l x) (d y) ((he x y).mp p),
    fun x y p => hn (l x) (d y) (mt (he x y).mpr p)⟩

end

end Cslib.Communication.Hierarchy.AM
