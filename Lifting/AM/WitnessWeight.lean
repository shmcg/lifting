/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.ZeroBasic
public import Lifting.AM.SpectralBasic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The Möbius norm and rectangle intersections

The coefficient bound below is dual to the sum of absolute Möbius coefficients.
The degree never enters because the product of any set of rectangle indicators
is again a rectangle indicator.
-/

@[expose] public section

namespace Cslib.Communication.Hierarchy.AM

open Finset
open scoped Classical
noncomputable section

variable {ι X Y : Type} [DecidableEq ι]

/-- Real coefficient-weight bound, expressed by testing linear functionals
bounded on the individual monomials. -/
def CoeffBound (P : Finset ι → ℝ) (w : ℝ) : Prop :=
  0 ≤ w ∧ ∀ (e : (Finset ι → ℝ) →ₗ[ℝ] ℝ) (D : ℝ), 0 ≤ D →
    (∀ B : Finset ι, |e (fun S => if B ⊆ S then 1 else 0)| ≤ D) →
    |e P| ≤ w * D

variable {P Q : Finset ι → ℝ} {w v : ℝ} {n : ℕ}

/-- Every explicit real monomial expansion gives its usual ℓ₁ bound. -/
theorem coeffBound_sum {J : Type} (s : Finset J) (a : J → ℝ) (B : J → Finset ι) :
    CoeffBound (fun S => ∑ j ∈ s, a j * (if B j ⊆ S then 1 else 0))
      (∑ j ∈ s, |a j|) := by
  refine ⟨sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro e D _ h
  let u : J → Finset ι → ℝ := fun j S => if B j ⊆ S then 1 else 0
  have eq : (fun S => ∑ j ∈ s, a j * (if B j ⊆ S then (1:ℝ) else 0)) =
      ∑ j ∈ s, a j • u j := by
    ext S
    simp [u]
  rw [eq, map_sum, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [map_smul, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (h (B j)) (abs_nonneg _)

theorem CoeffBound.add (hp : CoeffBound P w) (hq : CoeffBound Q v) :
    CoeffBound (fun S => P S + Q S) (w + v) := by
  refine ⟨add_nonneg hp.1 hq.1, ?_⟩
  intro e D hd he
  change |e (P + Q)| ≤ _
  rw [map_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hp.2 _ _ hd he) (hq.2 _ _ hd he))

/-- The monomial with support B times the monomial with support C has support B ∪ C. -/
theorem CoeffBound.mul (hp : CoeffBound P w) (hq : CoeffBound Q v) :
    CoeffBound (fun S => P S * Q S) (w * v) := by
  refine ⟨mul_nonneg hp.1 hq.1, ?_⟩
  intro e D hd he
  rw [mul_assoc]
  apply hp.2 (e.comp (LinearMap.mulRight ℝ Q)) _ (mul_nonneg hq.1 hd)
  intro B
  let u : Finset ι → ℝ := fun S => if B ⊆ S then 1 else 0
  apply hq.2 (e.comp (LinearMap.mulLeft ℝ u)) _ hd
  intro C
  change |e (u * (fun S => if C ⊆ S then 1 else 0))| ≤ _
  have eq : u * (fun S => if C ⊆ S then 1 else 0) =
      (fun S => if B ∪ C ⊆ S then 1 else 0) := by
    ext S
    by_cases h : B ⊆ S <;> simp [u, union_subset_iff, h]
  rw [eq]
  exact he _

theorem Weight.coeffBound (hp : Weight P n) : CoeffBound P n := by
  induction hp with
  | zero =>
    refine ⟨by simp, fun e _ _ _ => ?_⟩
    change |e 0| ≤ _
    simp
  | monomial B =>
    refine ⟨by simp, fun e D _ he => ?_⟩
    simpa using he B
  | @neg P n _ ih =>
    refine ⟨ih.1, fun e D hd he => ?_⟩
    change |e (-P)| ≤ _
    simpa using ih.2 e D hd he
  | add _ _ ih ih' => simpa only [Nat.cast_add] using ih.add ih'
  | mono _ h ih =>
    refine ⟨by positivity, fun e D hd he => ?_⟩
    exact (ih.2 e D hd he).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hd)
  | @smul P n a _ h ih =>
    refine ⟨ih.1, fun e D hd he => ?_⟩
    change |e (a • P)| ≤ _
    rw [map_smul, smul_eq_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (ih.2 e D hd he)

variable [Fintype ι]

/-- The set of labels at a pair of inputs on a fixed public tape. -/
def labels (A : ι → X → Prop) (B : ι → Y → Prop) (x : X) (y : Y) : Finset ι :=
  univ.filter fun i => A i x ∧ B i y

omit [DecidableEq ι] in
theorem labels_nonempty (A : ι → X → Prop) (B : ι → Y → Prop) (x : X) (y : Y) :
    (labels A B x y).Nonempty ↔ ∃ i, A i x ∧ B i y := by
  simp [labels, Finset.Nonempty]

/-- Substituting the indicator of each rectangle for its variable preserves
the bound, under any linear test small on rectangles. -/
theorem CoeffBound.labels_le (hp : CoeffBound P w) {f : X → Y → Prop} {d : ℕ}
    (ψ : Separator f d) (A : ι → X → Prop) (B : ι → Y → Prop) :
    |ψ.eval (fun x y => P (labels A B x y))| ≤ w * (1 / 2^d) := by
  let sub : (Finset ι → ℝ) →ₗ[ℝ] (X → Y → ℝ) :=
    { toFun := fun G x y => G (labels A B x y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply hp.2 (ψ.eval.comp sub) _ (by positivity)
  intro I
  have eq : sub (fun S => if I ⊆ S then 1 else 0) =
      (fun x y => if (∀ i ∈ I, A i x) ∧ (∀ i ∈ I, B i y) then 1 else 0) := by
    funext x y
    have : I ⊆ labels A B x y ↔ (∀ i ∈ I, A i x) ∧ (∀ i ∈ I, B i y) := by
      simp only [Finset.subset_iff, labels, mem_filter, mem_univ, true_and, forall_and]
    change (if I ⊆ labels A B x y then _ else _) = _
    simp only [this]
  rw [LinearMap.comp_apply, eq]
  convert ψ.rect (fun x => ∀ i ∈ I, A i x) (fun y => ∀ i ∈ I, B i y) using 4
  funext y
  split_ifs <;> rfl

end
end Cslib.Communication.Hierarchy.AM
