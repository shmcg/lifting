module

public import Lifting.Collision.Rect
public import Mathlib.Data.Fintype.Prod

/-! # A rectangular partition certifying a discarded occurrence

Alice reports the discarded tag. Bob then names a pair witnessing why it
cannot be feasible. Each refined rectangle may have a different witness.
-/

@[expose] public section

namespace Collision
open Finset

/-- A tag and a witness suffice to charge one discarded rectangle. -/
theorem discard {X Y D P : Type} [DecidableEq X] [DecidableEq Y]
    [Fintype D] [Fintype P] [Nonempty P] {ε : ℝ}
    (L : (X → Y → ℝ) →ₗ[ℝ] ℝ) (S : Finset X) (T : Finset Y)
    (d : X → D) (R : P → X → Y → Prop)
    (h : ∀ e y, y ∈ T → ∃ p : P, ∀ x ∈ S, d x = e → R p x y)
    (hL : ∀ A B p, (∀ x ∈ A, ∀ y ∈ B, R p x y) → |L (rect A B)| ≤ ε) :
    |L (rect S T)| ≤ ((Fintype.card D * Fintype.card P : ℕ) : ℝ)*ε := by
  classical
  let p : D → Y → P := fun e y =>
    if hy : y ∈ T then (h e y hy).choose else Classical.arbitrary P
  let A (q : D × P) := S.filter fun x => d x = q.1
  let B (q : D × P) := T.filter fun y => p q.1 y = q.2
  have hp (q : D × P) : ∀ x ∈ A q, ∀ y ∈ B q, R q.2 x y := by
    intro x hx y hy
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    rw [← he]
    simp only [p, dite_eq_left hy]
    exact (h q.1 y hy).choose_spec x hx hd
  have hpart : rect S T = ∑ q : D × P, rect (A q) (B q) := by
    funext x y
    simp only [Finset.sum_apply]
    rw [sum_eq_single (d x, p (d x) y)]
    · simp [A, B, rect]
    · intro q _ hq
      refine ite_eq_right fun hv => ?_
      have h₁ := (mem_filter.mp hv.1).2
      have h₂ := (mem_filter.mp hv.2).2
      exact hq (Prod.ext h₁.symm (by simpa only [h₁] using h₂.symm))
    · simp
  rw [hpart, map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum fun q _ => hL (A q) (B q) q.2 (hp q)).trans_eq (by simp)

end Collision
