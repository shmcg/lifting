/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.ZeroDraw
public import Lifting.AM.ZeroGlobal

/-!
# Obstruction to a joint realization of the full local laws

If the full laws agree in every cell, a fixed positive-mass tape of the
global draw must meet every local support condition. Applying the rank
bound to this one tape gives the obstruction.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM.Marginals

open Finset
open scoped Classical

variable {n K : ℕ}

/-- A single distribution on families realizes the prescribed distribution
of the full set of accepting labels in every cell. -/
def Realizes (G : Draw (Family n K)) (P : Word n → Word n → Draw (Finset (Fin K))) : Prop :=
  ∀ x y (f : Finset (Fin K) → ℝ),
    (P x y).mean f = G.mean (fun g => f (labels g.1 g.2 x y))

private theorem support {G : Draw (Family n K)}
    {P : Word n → Word n → Draw (Finset (Fin K))} (h : Realizes G P)
    (i : G.Ω) (hi : G.mass i ≠ 0) (x y : Word n) (Q : Finset (Fin K) → Prop)
    (hQ : ∀ j, Q ((P x y).out j)) : Q (labels (G.out i).1 (G.out i).2 x y) := by
  let f (S : Finset (Fin K)) : ℝ := if Q S then 0 else 1
  have hf : G.mean (fun g => f (labels g.1 g.2 x y)) = 0 := by
    rw [← h, Draw.mean]
    exact sum_eq_zero fun j _ => by simp [f, hQ j]
  unfold Draw.mean at hf
  have hz := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (G.nonneg j) (show 0 ≤ f (labels (G.out j).1 (G.out j).2 x y) by
        unfold f
        split <;> simp))).mp hf i (mem_univ i)
  by_contra hn
  exact hi (by simpa [f, hn] using hz)

/-- Singleton counts on disjoint cells and even counts elsewhere force
any joint realization of the local laws to use at least 2^n labels. -/
theorem impossible (hk : K < 2^n) (P : Word n → Word n → Draw (Finset (Fin K)))
    (hy : ∀ x y, disj n x y → ∀ i, ((P x y).out i).card = 1)
    (hn : ∀ x y, ¬disj n x y → ∀ i, Even ((P x y).out i).card) :
    ¬ ∃ G : Draw (Family n K), Realizes G P := by
  rintro ⟨G, h⟩
  have hex : ∃ i, G.mass i ≠ 0 := by
    by_contra! hz
    exact zero_ne_one ((sum_eq_zero fun i _ => hz i).symm.trans G.total)
  obtain ⟨i, hi⟩ := hex
  apply hk.not_ge
  exact parity_rank (G.out i).1 (G.out i).2
    (fun x y hxy => support h i hi x y (fun S => S.card = 1) (hy x y hxy))
    (fun x y hxy => support h i hi x y (fun S => Even S.card) (hn x y hxy))

end Cslib.Communication.Hierarchy.AM.Marginals
