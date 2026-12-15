/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lifting.Lines.Transfer
public import Lifting.Lines.GridDegree
public import Lifting.Lines.Trace

/-!
# Tight bounds for the End of Potential Line grid

Every selector changes on at least half of the directions at some
critical path. The transfer gives a linear lower bound in the number
of transitions. Following the path attains this order of growth.
We state both bounds in terms of the number of vertices by squaring.
-/

public section

namespace Cslib.Communication.Lifting.Lines.Grid
open Cslib.Logic.PL.StabbingPlanes

theorem card_vertex (L : ℕ) : Fintype.card (Vertex L) = (L + 2) * (2 * L + 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]

theorem card_coord (L : ℕ) : Fintype.card (Coord L) = 4 * Fintype.card (Vertex L) := by
  rw [Fintype.card_prod, show Fintype.card (Bool × Bool) = 4 by decide, mul_comm]

theorem cbs (L : ℕ) : CbsAtLeast (@relation L) ((L + 1) / 2) := by
  have he : (fun z : Coord L → Bool => Variant.answer false (edge z)) = @relation L :=
    funext fun z => funext fun a => propext (Variant.answer_sink z a)
  rw [← he]
  exact Variant.narrow_cbs L false

/-- Real communication is at least a constant times the grid length. -/
theorem real_lower {L : ℕ}
    (p : RealProtocol (Coord L → Fin 16) (Coord L → BalancedTable (Fin 16)) (Vertex L))
    (hp : ∀ x y, relation (fun i => decide (x i ∈ (y i).val)) (p.run x y)) :
    L ≤ 2 * (288 * 50672) * p.depth := by
  have h := real_of_cbs (cbs L) p hp
  omega

/-- In terms of vertex count, a square-root lower bound for every nontrivial grid. -/
theorem sqrt_lower {L : ℕ} (hL : 0 < L)
    (p : RealProtocol (Coord L → Fin 16) (Coord L → BalancedTable (Fin 16)) (Vertex L))
    (hp : ∀ x y, relation (fun i => decide (x i ∈ (y i).val)) (p.run x y)) :
    Fintype.card (Vertex L) ≤ (3 * (2 * (288 * 50672)) * p.depth) ^ 2 := by
  have h := real_lower p hp
  rw [card_vertex, sq]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- The path-following protocol gives the matching square-root upper bound. -/
theorem sqrt_upper (L : ℕ) :
    ∃ p : RealProtocol (Coord L → Fin 16) (Coord L → BalancedTable (Fin 16)) (Vertex L),
      p.depth ^ 2 ≤ 400 * Fintype.card (Vertex L) ∧
      ∀ x y, relation (fun i => decide (x i ∈ (y i).val)) (p.run x y) := by
  obtain ⟨p, hd, hp⟩ := exists_real_protocol L
  refine ⟨p, (Nat.pow_le_pow_left hd 2).trans ?_, hp⟩
  rw [Nat.mul_pow, card_vertex, sq (L + 1)]
  exact Nat.mul_le_mul_left 400 (Nat.mul_le_mul (by omega) (by omega))

end Cslib.Communication.Lifting.Lines.Grid
