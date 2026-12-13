/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Rows
public import Lifting.AM.Growth
public import Lifting.AM.Cost
public import Lifting.AM.AmplifyRank
public import Lifting.AM.CodeEvaluation
public import Lifting.Hierarchy.Geometry
public import Lifting.Hierarchy.Universal
import Mathlib.Tactic.Positivity

/-!
# Simultaneous Arthur–Merlin lower bounds

A small protocol for *any* of the three problems gives the coded block
recurrence. Iterating with the minimum of their costs gives lower bounds
on the same infinite sequence of sizes.
-/

public noncomputable section
namespace Cslib.Communication.Hierarchy.AM

open Filter

private def targets (t s c : ℕ) : Prop :=
  Has c (2/3) (1/3) (tribesRect (2^s) (2^t)) ∨
  Has c (2/3) (1/3) (fun x y => ¬ tribesRect (2^s) (2^t) x y) ∨
  Has c (2/3) (1/(2:ℝ)^s) (disj (2^t))

private def jointCost (t s : ℕ) : ℕ :=
  min (minCost (2/3) (1/3) (tribesRect (2^s) (2^t)))
    (min (minCost (2/3) (1/3) (fun x y => ¬ tribesRect (2^s) (2^t) x y))
      (minCost (2/3) (1/(2:ℝ)^s) (disj (2^t))))

private theorem joint_spec (t s : ℕ) : targets t s (jointCost t s) := by
  have combine {a b : ℕ} (ha : targets t s a) (hb : targets t s b) :
      targets t s (min a b) := by
    rcases min_choice a b with h|h
    · exact h.symm ▸ ha
    · exact h.symm ▸ hb
  refine combine ?_ (combine ?_ ?_)
  · exact Or.inl (minCost_spec (by norm_num) (by norm_num) _)
  · exact Or.inr (Or.inl (minCost_spec (by norm_num) (by norm_num) _))
  · exact Or.inr (Or.inr (minCost_spec (by norm_num) (by positivity) _))

private theorem joint_le {t s c : ℕ} (hc : targets t s c) : jointCost t s ≤ c := by
  unfold jointCost
  rcases hc with h|h|h
  · exact (min_le_left _ _).trans h.cost_le
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans h.cost_le)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans h.cost_le)

private theorem joint_lower (rigid : WalshRigidity) {P q : ℕ}
    (codes : GoodSquares P q) (hq : 1 ≤ q) (s : ℕ → ℕ)
    (hdiv : Tendsto s atTop atTop) (hs : ∀ᶠ t in atTop, s t ≤ t) :
    ∃ K : ℕ, 0 < K ∧ ∀ T : ℕ, ∃ t ≥ T, t^2*s t ≤ K*(jointCost t (s t))^2 := by
  let p (m : ℕ) := minCost (3/5) (2/5) (masked m)
  have spec (m) : Has (p m) (3/5) (2/5) (masked m) :=
    minCost_spec (by norm_num) (by norm_num) _
  obtain ⟨C, hC⟩ := masked_lower rigid
  have hlo : ∀ᶠ m in atTop, m ≤ C * (p m + 1)^2 := by
    filter_upwards [eventually_ge_atTop 16] with m hm
    exact hC _ _ hm (spec m)
  obtain ⟨B, hamp⟩ := amplify_to (1/(10000*(q:ℝ))) (by positivity)
  let D := 2*P+10+2*B
  have hD : 1 ≤ D := by unfold D; omega
  refine growth_tribes p (fun t => jointCost t (s t)) s C D hD hlo hdiv hs ?_
  obtain ⟨L, hL⟩ := eventually_atTop.1 hs
  filter_upwards [(budget_tendsto hlo).eventually (eventually_ge_atTop L)] with m hm
  intro r t hr hsr ht
  have hst := hL t (hm.trans ((Nat.le_mul_of_pos_left _ hD).trans ht))
  have hsr' : (2*P+10)*r ≤ s t :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hsr
  have hsize : P*r*2^(B*(p m+1)) ≤ 2^t := by
    have h₁ : 2*(P*r) ≤ t := by
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (hsr'.trans hst)
    have h₂ : 2*(B*(p m+1)) ≤ t := by
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans ht
    calc
      _ ≤ 2^(P*r)*2^(B*(p m+1)) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (tribes_step codes hq hr hsr' hsize (hamp (spec m)) (joint_spec t (s t))).cost_le

/-- For every growing row exponent s(t) at most t, the three costs are
simultaneously Ω(t √s(t)) infinitely often. -/
theorem joint_lower_bound (rigid : WalshRigidity) {P q : ℕ}
    (codes : GoodSquares P q) (hq : 1 ≤ q) (s : ℕ → ℕ)
    (hdiv : Tendsto s atTop atTop) (hs : ∀ᶠ t in atTop, s t ≤ t) :
    ∃ K : ℕ, 0 < K ∧ ∀ T : ℕ, ∃ t ≥ T, ∀ c,
      (Has c (2/3) (1/3) (tribesRect (2^(s t)) (2^t)) ∨
       Has c (2/3) (1/3) (fun x y => ¬ tribesRect (2^(s t)) (2^t) x y) ∨
       Has c (2/3) (1/(2:ℝ)^(s t)) (disj (2^t))) → t^2*s t ≤ K*c^2 := by
  obtain ⟨K, hk, hl⟩ := joint_lower rigid codes hq s hdiv hs
  refine ⟨K, hk, fun T => ?_⟩
  obtain ⟨t, ht, bound⟩ := hl T
  exact ⟨t, ht, fun c hc => bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (joint_le (t := t) (s := s t) hc) _))⟩

/-- Constant-error Tribes and its complement at the same sizes. -/
theorem tribes_lower (prices : HasRectanglePrices) (ev : HasTowerEvaluations) :
    ∃ K : ℕ, 0 < K ∧ ∀ T : ℕ, ∃ t ≥ T, ∀ c,
      (Has c (2/3) (1/3) (tribes (2^t)) ∨
       Has c (2/3) (1/3) (fun x y => ¬ tribes (2^t) x y)) → t^3 ≤ K*c^2 := by
  obtain ⟨K, hk, hl⟩ := joint_lower_bound (walshRigidity_of_prices prices)
    (goodSquares_of_field64 (field64Squares_of_evaluation ev)) (by decide)
    (fun t => t) tendsto_id (Eventually.of_forall fun _ => le_rfl)
  refine ⟨K, hk, fun T => ?_⟩
  obtain ⟨t, ht, bound⟩ := hl T
  refine ⟨t, ht, fun c hc => ?_⟩
  rw [pow_succ]
  exact bound c (hc.elim Or.inl (fun h => Or.inr (Or.inl h)))

/-- Even arbitrarily slowly vanishing soundness precludes O(log N) cost. -/
theorem disj_vanishing (prices : HasRectanglePrices) (ev : HasTowerEvaluations)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (nhds 0)) (C T : ℕ) :
    ∃ t ≥ T, ¬ Has (C*t) (2/3) (δ t) (disj (2^t)) := by
  obtain ⟨t, ht, u, hu, h⟩ := vanishing_soundness jointCost
    (joint_lower (walshRigidity_of_prices prices)
      (goodSquares_of_field64 (field64Squares_of_evaluation ev)) (by decide)) δ hδ C T
  exact ⟨t, ht, fun hc => h.not_ge
    (joint_le (t := t) (s := u) (Or.inr (Or.inr (hc.relax le_rfl hu))))⟩

end Cslib.Communication.Hierarchy.AM
