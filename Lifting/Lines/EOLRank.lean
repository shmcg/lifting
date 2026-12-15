/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lifting.Lines.EOL
public import Lifting.Index.BalancedCorrelation
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-!
# A linear-size algebraic tiling for lifted End of Line

Each edge lookup has at most sixteen distinct rows. It contributes to the
charge of its head and its tail, so the rank budget is at most 32 per edge
plus the constant term at the designated source.
-/

public section

namespace Cslib.Communication.Lifting.Lines

open Finset

variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
variable (F : Type*) [Field F]

private theorem charge_tiling {X Y : Type} [Finite Y]
    (src dst : E → V) (s : V) (z : X → Y → E → Bool)
    (B : E → Matrix X Y F) (hB : ∀ e, (B e).rank ≤ 16)
    (hread : ∀ e x y, B e x y = if z x y e then 1 else 0) :
    ∃ M : V → Matrix X Y F,
      (∀ v x y, M v x y ≠ 0 → eol src dst s (z x y) v) ∧
      (∑ v, M v) = Matrix.of (fun _ _ => (1 : F)) ∧
      (∑ v, (M v).rank) ≤ 1 + 32 * Fintype.card E := by
  classical
  let J : Matrix X Y F :=
    Matrix.vecMulVec (fun _ => 1) (fun _ => 1)
  let C (v : V) := if v = s then J else 0
  let D (f : E → V) (v : V) := ∑ e : E, if f e = v then B e else 0
  let M (v : V) := C v + D dst v - D src v
  have hM (v : V) (x : X) (y : Y) :
      M v x y = eolCharge F src dst s (z x y) v := by
    have ha (P : Prop) [Decidable P] (U : Matrix X Y F) :
        (if P then U else 0) x y = if P then U x y else 0 := by split <;> rfl
    simp [M, C, D, J, ha, Matrix.sum_apply, Matrix.vecMulVec_apply, eolCharge,
      eolDeg_cast, hread]
  refine ⟨M, ?_, ?_, ?_⟩
  · intro v x y hv
    by_contra h
    exact hv ((hM v x y).trans (eolCharge_zero F src dst s _ v h))
  · ext x y
    simp only [Matrix.sum_apply, hM, Matrix.of_apply]
    exact sum_eolCharge F src dst s _
  have hC : ∑ v, (C v).rank ≤ 1 := by
    have h (v : V) : (C v).rank = if v = s then J.rank else 0 := by
      unfold C
      split <;> simp
    simp only [h, sum_ite_eq', mem_univ, ite_true]
    exact Matrix.rank_vecMulVec_le _ _
  have hD (f : E → V) : ∑ v, (D f v).rank ≤ Fintype.card E * 16 := by
    calc
      _ ≤ ∑ v : V, ∑ e : E, if f e = v then (16 : ℕ) else 0 := by
        refine sum_le_sum fun v _ => ?_
        refine (le_sum_of_subadditive (Matrix.rank (m := X) (n := Y) (R := F)) Matrix.rank_zero.le
          Cslib.ForMathlib.Matrix.rank_add_le univ
          (fun e => if f e = v then B e else 0)).trans ?_
        refine sum_le_sum fun e _ => ?_
        split
        · exact hB e
        · exact Matrix.rank_zero.le
      _ = _ := by rw [sum_comm]; simp
  calc
    _ ≤ ∑ v, ((C v).rank + (D dst v).rank + (D src v).rank) := by
      exact sum_le_sum fun v _ => (Matrix.rank_sub_le _ _).trans
        (Nat.add_le_add_right (Cslib.ForMathlib.Matrix.rank_add_le _ _) _)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib]
      have := hD dst
      have := hD src
      omega

/-- An all-field algebraic tiling for End of Line lifted by balanced Index on
16 addresses. Each tile is labeled by a vertex. -/
theorem eol_rank_sum_le (src dst : E → V) (s : V) :
    ∃ M : V → Matrix (E → Fin 16) (E → BalancedTable (Fin 16)) F,
      (∀ v x y, M v x y ≠ 0 → eol src dst s (fun e => decide (x e ∈ (y e).val)) v) ∧
      (∑ v, M v) = Matrix.of (fun _ _ => (1 : F)) ∧
      (∑ v, (M v).rank) ≤ 1 + 32 * Fintype.card E := by
  classical
  let G : Matrix (Fin 16) (BalancedTable (Fin 16)) F :=
    Matrix.of fun i b => if i ∈ b.val then 1 else 0
  let B (e : E) : Matrix (E → Fin 16) (E → BalancedTable (Fin 16)) F :=
    G.submatrix (fun x => x e) (fun y => y e)
  have hB (e : E) : (B e).rank ≤ 16 :=
    (Matrix.rank_submatrix_le G _ _).trans (by simpa using G.rank_le_card_height)
  refine charge_tiling F src dst s (fun x y e => decide (x e ∈ (y e).val)) B hB ?_
  intro e x y
  simp [B, G]

end Cslib.Communication.Lifting.Lines
