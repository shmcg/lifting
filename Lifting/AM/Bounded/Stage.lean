/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.Bounded.Stop
public import Lifting.AM.Bounded.Round

@[expose] public section
noncomputable section
namespace UAM.Bounded
open scoped Classical

/-! # Composing one stage with any search at the next scale

We count down the number of remaining rounds. On a double pass, the
continuation sees only the smaller orientation computed from public
history. A nonpassing pair reduces the potential unless it certifies a hit.
-/

variable {n c k r b : ℕ} {τ ε B L : ℝ}

/-- Completeness is needed only when the orientation is accurate and a
witness exists. Soundness applies to all inputs and all splits. -/
def Search (C : Family n c k) (r : ℕ) (τ ε B L : ℝ) : Prop :=
  ∀ χ : Cand c r → W n → ℝ, (∀ S E, 0 ≤ χ S E ∧ χ S E ≤ 1) →
    Solves (fun d x y => Found C x y ∧ Accurate C τ χ d x y) (Found C) ε B L

private theorem play (C : Family n c k) (ht : 0 < τ) (hu : τ ≤ 1/100) (hb : 1 ≤ b)
    (hc : Fintype.card (Cand c r) ≤ 2^b) (he : 0 ≤ ε) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (next : Search C r (τ/512) ε B L)
    (χ : Cand c (r+r) → W n → ℝ) (hχ : ∀ S E, 0 ≤ χ S E ∧ χ S E ≤ 1)
    (u t : ℕ) (s : State n c r) (h : t + u = 32000*b) :
    Solves (Valid C b τ χ t s) (Found C)
      (ε + (u:ℝ) * (2 / (10^9*(b:ℝ)^2)))
      (B + (u:ℝ) * (10^14*(b:ℝ)^2/τ))
      (L + (u:ℝ) * (4 + 4*(b:ℝ))) := by
  induction u generalizing t s with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have none : ∀ d x y, ¬ Valid C b τ χ t s d x y := by
      intro d x y v
      have := time_limit ht hu hb v
      omega
    exact (reject (R := Found C) none).weaken (fun _ _ _ h => h) he hB hL
  | succ u ih =>
    simp only [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    rw [add_assoc _ (4:ℝ) (4*(b:ℝ))]
    refine roundStep C hb hc ht hu
      (menu b C.A s.A s.B (aLoss χ)) (menu b C.B s.A s.B (bLoss χ))
      (menu_bound _ _ _ _ _ (aLoss_bound hχ)) (menu_bound _ _ _ _ _ (bLoss_bound hχ))
      (show 0 ≤ ε + (u:ℝ) * (2 / (10^9*(b:ℝ)^2)) by positivity) ?_
    intro i j
    by_cases hstop : i = none ∧ j = none
    · obtain ⟨rfl,rfl⟩ := hstop
      refine (next (smaller b τ χ s) (smaller_bound _ _ _ _)).weaken ?_
        (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_right (by positivity))
      rintro d x y ⟨v,ha,hb',_⟩
      exact ⟨v.found, at_stop ht hu hb hχ v ha hb'⟩
    · refine (ih (t+1) (advance s hχ i j) (by omega)).weaken ?_ le_rfl le_rfl le_rfl
      rintro d x y ⟨v,ha,hb',hi,hj⟩
      exact at_update ht hu hb hχ hstop v ha hb' hi hj

theorem stage (C : Family n c k) (ht : 0 < τ) (hu : τ ≤ 1/100) (hb : 1 ≤ b)
    (hc : Fintype.card (Cand c r) ≤ 2^b) (he : 0 ≤ ε) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (next : Search C r (τ/512) ε B L) :
    Search C (r+r) τ
      (ε + ((32000*b:ℕ):ℝ) * (2 / (10^9*(b:ℝ)^2)))
      (B + ((32000*b:ℕ):ℝ) * (10^14*(b:ℝ)^2/τ))
      (L + ((32000*b:ℕ):ℝ) * (4 + 4*(b:ℝ))) := by
  intro χ hχ
  refine (play C ht hu hb hc he hB hL next χ hχ (32000*b) 0 (start n c r)
    (by simp)).weaken ?_ le_rfl le_rfl le_rfl
  exact fun _ _ _ h => valid_zero ht hu hb hc h.1 h.2

end UAM.Bounded
