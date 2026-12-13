/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.ZeroParity
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Powerset

/-! # Permuting a set of accepting labels -/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM.Marginals

open Finset

variable {K : ℕ}

/-- Relabel a subset by taking its preimage under a permutation. -/
def pull (σ : Equiv.Perm (Fin K)) (S : Finset (Fin K)) := univ.filter fun i => σ i ∈ S

/-- Indicator that all queried labels occur. -/
def includeAll (U S : Finset (Fin K)) : ℝ := if U ⊆ S then 1 else 0

@[simp]
theorem mem_pull {σ : Equiv.Perm (Fin K)} {S : Finset (Fin K)} {i : Fin K} :
    i ∈ pull σ S ↔ σ i ∈ S := by simp [pull]

@[simp]
theorem card_pull (σ : Equiv.Perm (Fin K)) (S : Finset (Fin K)) :
    (pull σ S).card = S.card := by
  apply card_bij (fun i _ => σ i)
  · exact fun _ hi => mem_pull.mp hi
  · exact fun _ _ _ _ h => σ.injective h
  · exact fun i hi => ⟨σ.symm i, by simpa using hi, σ.apply_symm_apply i⟩

end Cslib.Communication.Hierarchy.AM.Marginals
