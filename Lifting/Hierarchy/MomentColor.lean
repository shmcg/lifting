/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Coloring by a commuting family of projectors

A common eigenbasis for finitely many commuting idempotents exists over any
field. Selecting a basis vector fixed by each nonzero projector gives a
proper coloring whenever the projectors on an edge annihilate one another.
-/

public section

namespace Cslib.Communication.Hierarchy

variable {V F E : Type} [Field F] [AddCommGroup E] [Module F E]

/-- Each new projector splits the old common eigenvectors into two components,
one fixed and one killed, which retain all previous eigenvalue equations. -/
private theorem span_common_eigenvectors (X : V → Module.End F E)
    (hi : ∀ v, X v * X v = X v) (hc : ∀ v w, X v * X w = X w * X v)
    (s : Finset V) :
    Submodule.span F {x : E | ∀ v ∈ s, X v x = 0 ∨ X v x = x} = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s _ ih =>
    apply top_unique
    rw [← ih]
    apply Submodule.span_le.mpr
    intro x hx
    have hfix : X v (X v x) = X v x := LinearMap.congr_fun (hi v) x
    have hcomm (w : V) : X w (X v x) = X v (X w x) :=
      LinearMap.congr_fun (hc w v) x
    have h₁ : ∀ w ∈ insert v s, X w (X v x) = 0 ∨ X w (X v x) = X v x := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact .inr hfix
      rw [hcomm w]
      rcases hx w hw with hz | hf
      · exact .inl (by rw [hz, map_zero])
      · exact .inr (by rw [hf])
    have h₂ : ∀ w ∈ insert v s, X w (x - X v x) = 0 ∨ X w (x - X v x) = x - X v x := by
      intro w hw
      rw [map_sub]
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact .inl (by rw [hfix, sub_self])
      rw [hcomm w]
      rcases hx w hw with hz | hf
      · exact .inl (by rw [hz, map_zero, sub_self])
      · exact .inr (by rw [hf])
    have heq : x - X v x + X v x = x := sub_add_cancel _ _
    exact heq ▸ Submodule.add_mem _ (Submodule.subset_span h₂) (Submodule.subset_span h₁)

/-- Nonzero commuting projectors with zero product on each edge give a
coloring with at most the dimension of the underlying vector space. -/
theorem color_of_projectors [Fintype V] [FiniteDimensional F E]
    (edge : V → V → Prop) (X : V → Module.End F E) (hn : ∀ v, X v ≠ 0)
    (hi : ∀ v, X v * X v = X v) (hc : ∀ v w, X v * X w = X w * X v)
    (he : ∀ v w, edge v w → X v * X w = 0) :
    ∃ c : V → Fin (Module.finrank F E), ∀ v w, edge v w → c v ≠ c w := by
  classical
  obtain ⟨b, hb, hspan, hli⟩ :=
    exists_linearIndependent F {x : E | ∀ v ∈ Finset.univ, X v x = 0 ∨ X v x = x}
  rw [span_common_eigenvectors X hi hc] at hspan
  have hchoose (v : V) : ∃ u : b, X v u.val ≠ 0 := by
    by_contra! h
    exact hn v (LinearMap.ext_on hspan fun x hx => h ⟨x, hx⟩)
  choose c hne using hchoose
  let B : Module.Basis b F E := Module.Basis.mk hli (by simpa using hspan.ge)
  let f := B.indexEquiv (Module.finBasis F E)
  refine ⟨fun v => f (c v), ?_⟩
  intro v w hedge heq
  have hw : X w (c w).val = (c w).val :=
    (hb (c w).property w (Finset.mem_univ w)).resolve_left (hne w)
  have hzero := LinearMap.congr_fun (he v w hedge) (c w).val
  rw [mul_apply_eq_comp, hw, LinearMap.zero_apply] at hzero
  apply hne v
  rw [f.injective heq]
  exact hzero

end Cslib.Communication.Hierarchy
