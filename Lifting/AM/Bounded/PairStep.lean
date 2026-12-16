/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.Bounded.Sampler
public import Lifting.AM.Bounded.Protocol
public import Lifting.AM.Bounded.Calculus
public import Lifting.AM.Bounded.Weaken

/-!
# One round of proposals

Each player samples using only their own input and split. Bob's
sampling law ignores Alice's choice in this round, so the two
independent proposals can be recorded sequentially.
-/

@[expose] public section

noncomputable section
namespace UAM.Bounded
open scoped Classical

variable {n b : ℕ} {I : Type} [Fintype I] [Nonempty I] {τ ε B L : ℝ}
  {H : W n → W n → W n → Prop} {R : W n → W n → Prop}

private lemma menu_length (hb : 1 ≤ b) (hc : Fintype.card I ≤ 2^(b+1)) :
    Real.log (Fintype.card I) ≤ 2 * (b:ℝ) := by
  have h1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h2 : (Fintype.card I:ℝ) ≤ 2^(b+1) := by exact_mod_cast hc
  refine (Real.log_le_log (by positivity) h2).trans ?_
  rw [Real.log_pow]
  have ht : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ((b+1:ℕ):ℝ))).trans ?_
  push_cast
  linarith only [h1]

/-- Two near-optimal proposals with additive costs for split sensitivity,
transcript length, and probability of failure. -/
theorem pairStep (hb : 1 ≤ b) (hc : Fintype.card I ≤ 2^(b+1))
    (hτ : 0 < τ) (hu : τ ≤ 1/100) (s t : W n → I → W n → ℝ)
    (hs : ∀ x i E, -1 ≤ s x i E ∧ s x i E ≤ 1)
    (ht : ∀ y i E, -1 ≤ t y i E ∧ t y i E ≤ 1)
    (hε : 0 ≤ ε)
    (next : ∀ i j, Solves (fun d x y => H d x y ∧ Near τ s d x i ∧ Near τ t d y j) R ε B L) :
    Solves H R (ε + 2/(10^9 * (b:ℝ)^2)) (B + 10^14 * (b:ℝ)^2/τ) (L + 4*(b:ℝ)) := by
  let δ := 1/(10^9 * (b:ℝ)^2)
  let C := 10^13 * (b:ℝ)^2/τ
  let ℓ := Real.log (Fintype.card I)
  have right (i : I) :
      Solves (fun d x y => H d x y ∧ Near τ s d x i) R (ε + δ) (B + 4*C) (L + ℓ) := by
    refine prepend (fun _ d' _ y => draw b τ t d' y) (fun d _ y => Near τ t d y)
      (fun _ d' _ y => draw_nonneg b τ t d' y)
      (fun _ d' _ y => draw_sum b τ t d' y)
      ⟨fun _ _ _ => 1, draw b τ t, fun _ _ _ _ _ => (one_mul _).symm⟩
      (fun _ y => draw_stable hb hτ hu t ht y)
      (fun d _ y _ => draw_failure hb hc τ t d y) hε ?_
    intro j
    exact (next i j).weaken
      (fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩) le_rfl le_rfl le_rfl
  have both : Solves H R (ε + δ + δ) (B + 4*C + 4*C) (L + ℓ + ℓ) :=
    prepend (fun d _ x _ => draw b τ s d x) (fun d x _ => Near τ s d x)
      (fun d _ x _ => draw_nonneg b τ s d x)
      (fun d _ x _ => draw_sum b τ s d x)
      ⟨draw b τ s, fun _ _ _ => 1, fun _ _ _ _ _ => (mul_one _).symm⟩
      (fun x _ => draw_stable hb hτ hu s hs x)
      (fun d x _ _ => draw_failure hb hc τ s d x)
      (add_nonneg hε (by unfold δ; positivity)) right
  refine both.weaken (fun _ _ _ h => h) ?_ ?_ ?_
  · unfold δ
    exact le_of_eq (by ring)
  · unfold C
    have hp : 0 ≤ (b:ℝ)^2/τ := by positivity
    linear_combination (2 * 10^13) * hp
  · unfold ℓ
    linarith only [menu_length hb hc]

end UAM.Bounded
