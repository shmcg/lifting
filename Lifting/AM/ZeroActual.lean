/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.ZeroGlobal
public import Lifting.AM.ZeroDraw
public import Lifting.AM.ZeroSymmetry

/-! # A joint rectangle law realizing the interpolated low-order moments -/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM.Marginals

open Finset

theorem Draw.mean_div {α : Type} (P : Draw α) (f : α → ℝ) (r : ℝ) :
    P.mean (fun i => f i / r) = P.mean f / r := by
  simp only [Draw.mean, div_eq_mul_inv, ← mul_assoc, ← sum_mul]

/-- Choose the multiplicity, coordinate and permutation before seeing either input.
The resulting joint law has an explicit formula for every inclusion probability. -/
theorem actual {n K : ℕ} (hn : 1 ≤ n) (P : Draw ℕ) (hP : ∀ i, 3 + P.out i ≤ K) :
    ∃ G : Draw (Family n K), ∀ x y (U : Finset (Fin K)),
      G.mean (fun g => includeAll U (labels g.1 g.2 x y)) =
        ((1 - (overlap x y : ℝ) / n) * (Nat.choose 1 U.card : ℝ) +
          ((overlap x y : ℝ) / n) * P.mean (fun m => (m.choose U.card : ℝ))) /
            (K.choose U.card : ℝ) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let D := (Draw.uniform (Fin n)).prod (Draw.uniform (Equiv.Perm (Fin K)))
  refine ⟨(P.prod D).map (fun t => genuine t.2.1 t.1 t.2.2), ?_⟩
  intro x y U
  simp only [D, Draw.mean_map, Draw.mean_prod, Draw.mean_uniform,
    labels_genuine, avg_include, Fintype.card_fin]
  rw [← Draw.mean_affine, ← Draw.mean_div]
  apply P.mean_congr
  intro i
  have e := avg_slots (P.out i) (hP i) x y
    (fun r => (r.choose U.card : ℝ) / (K.choose U.card : ℝ)) hn
  simpa only [add_div, mul_div_assoc] using e

end Cslib.Communication.Hierarchy.AM.Marginals
