/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Basic
public import Lifting.AM.SpectralTest

/-!
# A local reduction from ternary strings to disjointness
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM

open scoped Classical

/-- A signed rectangle test transfers along a local reduction. -/
def Separator.transfer {X Y X' Y' : Type} {f : X → Y → Prop} {g : X' → Y' → Prop}
    {d : ℕ} (Φ : Separator f d) (u : X → X') (v : Y → Y')
    (he : ∀ x y, f x y ↔ g (u x) (v y)) : Separator g d where
  eval := Φ.eval.comp
    ({ toFun := fun H x y => H (u x) (v y)
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } : (X' → Y' → ℝ) →ₗ[ℝ] (X → Y → ℝ))
  rect := fun a b => Φ.rect (fun x => a (u x)) (fun y => b (v y))
  gap := fun H hn hy hf => Φ.gap _ (fun x y => hn (u x) (v y))
    (fun x y h => hy (u x) (v y) ((he x y).mp h))
    (fun x y h => hf (u x) (v y) (mt (he x y).mpr h))

namespace Spectral

variable {m n : ℕ}

/-- For each position, take the singleton corresponding to its symbol. -/
def encode (e : Fin m × Fin 3 ↪ Fin n) (x : Cube m) : Word n :=
  fun j => decide (∃ i, e (i, x i) = j)

theorem apart_iff (e : Fin m × Fin 3 ↪ Fin n) (x y : Cube m) :
    apart x y ↔ disj n (encode e x) (encode e y) := by
  simp only [disj, encode, decide_eq_true_eq]
  constructor
  · rintro h j ⟨⟨i, hi⟩, ⟨k, hk⟩⟩
    obtain ⟨rfl, hh⟩ := Prod.mk.inj (e.injective (hi.trans hk.symm))
    exact h i hh
  · intro h i eq
    exact h (e (i, x i)) ⟨⟨i, rfl⟩, ⟨i, by rw [eq]⟩⟩

theorem reduce_disj {d : ℕ} (hn : 3*m ≤ n) (Φ : Separator (apart (m := m)) d) :
    Nonempty (Separator (disj n) d) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m × Fin 3) ≤ Fintype.card (Fin n) by
      simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm m] using hn)
  exact ⟨Φ.transfer (encode e) (encode e) (apart_iff e)⟩

end Spectral

end Cslib.Communication.Hierarchy.AM
