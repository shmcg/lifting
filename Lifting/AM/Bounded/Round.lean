/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.Bounded.PairStep
public import Lifting.AM.Bounded.Graph

/-!
# A pair of proposals and two exact checks

On each proposal the sender certifies membership of every label on
their side and the recipient checks whether any label is active on
the other side. Thus a successful check certifies a common label for
all split assignments, even if a sampled score was inaccurate.
-/

@[expose] public section

noncomputable section
namespace UAM.Bounded
open scoped Classical

theorem roundStep {n c k r b : ℕ} {τ ε B L : ℝ} {H : W n → W n → W n → Prop}
    (C : Family n c k) (hb : 1 ≤ b) (hc : Fintype.card (Cand c r) ≤ 2^b)
    (hτ : 0 < τ) (hu : τ ≤ 1/100)
    (s t : W n → Option (Cand c r) → W n → ℝ)
    (hs : ∀ x i E, -1 ≤ s x i E ∧ s x i E ≤ 1)
    (ht : ∀ y i E, -1 ≤ t y i E ∧ t y i E ≤ 1)
    (hε : 0 ≤ ε)
    (next : ∀ i j, Solves (fun d x y =>
      H d x y ∧ Near τ s d x i ∧ Near τ t d y j ∧
      ¬(live (C.A x) i ∧ test (C.B y) i) ∧ ¬(test (C.A x) j ∧ live (C.B y) j))
      (Found C) ε B L) :
    Solves H (Found C) (ε + 2/(10^9 * (b:ℝ)^2)) (B + 10^14 * (b:ℝ)^2/τ)
      (L + (4 + 4*(b:ℝ))) := by
  have hcard : Fintype.card (Option (Cand c r)) ≤ 2^(b+1) := by
    rw [Fintype.card_option, pow_succ]
    have : 0 < 2^b := by positivity
    omega
  rw [show L + (4 + 4*(b:ℝ)) = L+2+2+4*(b:ℝ) by ring]
  refine pairStep hb hcard hτ hu s t hs ht hε ?_
  intro i j
  refine checkRect (fun x => live (C.A x) i) (fun y => test (C.B y) i)
    (fun x y => found_left x y i) hε ?_
  refine checkRect (fun x => test (C.A x) j) (fun y => live (C.B y) j)
    (fun x y => found_right x y j) hε ?_
  exact (next i j).weaken (fun _ _ _ h =>
    ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2, h.1.2, h.2⟩) le_rfl le_rfl le_rfl

end UAM.Bounded
