/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.ZeroLocal
public import Lifting.AM.ZeroMarginal
public import Lifting.AM.ZeroImpossible

/-!
# A limitation of separate moment arguments for disjointness

For every order d ≥ n, even complete local laws can pass low-order joint
consistency and all separate inclusion tests without admitting any joint
rectangle realization. This is an obstruction to a proof strategy. It does
not rule out AM protocols for disjointness.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM.Marginals

open Finset
open scoped Classical

/-- Each input has its own accepting-label law. A common draw G reproduces
all its restrictions to at most d labels, and each inclusion event has a
convex rectangle decomposition. Nevertheless, no common draw reproduces
the full laws. Taking d = n only needs 800 n³ labels. -/
theorem separate_moment_obstruction {n d K : ℕ}
    (hn : 1 ≤ n) (hd : n ≤ d) (hlo : 800*n*d^2 ≤ K) (hhi : K < 2^n) :
    ∃ P : Word n → Word n → Draw (Finset (Fin K)),
      (∀ x y, disj n x y → ∀ i, ((P x y).out i).card = 1) ∧
      (∀ x y, ¬disj n x y → ∀ i, Even ((P x y).out i).card) ∧
      (∀ x y, ¬disj n x y → (P x y).mean (fun S => if S.Nonempty then 1 else 0) < 1/3) ∧
      (∃ G : Draw (Family n K), ∀ x y (V W : Finset (Fin K)), V.card ≤ d →
        (P x y).mean (fun S => if V ∩ S = W then 1 else 0) =
          G.mean (fun g => if V ∩ labels g.1 g.2 x y = W then 1 else 0)) ∧
      (∀ U : Finset (Fin K), ConvexRect (fun x y => (P x y).mean (includeAll U))) ∧
      ¬ ∃ G : Draw (Family n K), Realizes G P := by
  obtain ⟨P, G, hy, he, hr, hm, hb⟩ := local_draws hn hd hlo
  refine ⟨P, hy, he, hr, ⟨G, ?_⟩, ?_, impossible hhi P hy he⟩
  · intro x y V W hv
    exact restrict_eq (P x y) (G.map (fun g => labels g.1 g.2 x y)) (hm x y) V W hv
  · intro U
    by_cases h : U.card ≤ d
    · exact convex_small _ U G (fun x y => hm x y U h)
    · exact convex_large _ (show n ≤ U.card by omega) (fun x y => hb x y U)

end Cslib.Communication.Hierarchy.AM.Marginals
