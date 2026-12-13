/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.ZeroParity
import Mathlib.Tactic.Positivity

/-! # Finite probability spaces with arbitrary nonnegative real weights -/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM.Marginals

open Finset
open scoped Classical

/-- A finite probability space and an observable on it. -/
structure Draw (α : Type) where
  Ω : Type
  [fin : Fintype Ω]
  mass : Ω → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1
  out : Ω → α

attribute [instance] Draw.fin

namespace Draw
variable {α β : Type}

def mean (P : Draw α) (f : α → ℝ) : ℝ :=
  ∑ i, P.mass i * f (P.out i)

def map (P : Draw α) (g : α → β) : Draw β where
  Ω := P.Ω
  mass := P.mass
  nonneg := P.nonneg
  total := P.total
  out := fun i => g (P.out i)

theorem mean_map (P : Draw α) (g : α → β) (f : β → ℝ) :
    (P.map g).mean f = P.mean (fun a => f (g a)) := rfl

def uniform (α : Type) [Fintype α] [Nonempty α] : Draw α where
  Ω := α
  mass := fun _ => 1 / (Fintype.card α : ℝ)
  nonneg := fun _ => by positivity
  total := by
    have h : (Fintype.card α : ℝ) ≠ 0 := by positivity
    simp [nsmul_eq_mul, h]
  out := id

theorem mean_uniform [Fintype α] [Nonempty α] (f : α → ℝ) :
    (uniform α).mean f = (∑ i, f i) / Fintype.card α := by
  change (∑ i : α, 1 / (Fintype.card α : ℝ) * f i) = _
  rw [← mul_sum, div_mul_eq_mul_div, one_mul]

def prod (P : Draw α) (Q : Draw β) : Draw (α × β) where
  Ω := P.Ω × Q.Ω
  mass := fun i => P.mass i.1 * Q.mass i.2
  nonneg := fun i => mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, Q.total, P.total]
  out := fun i => (P.out i.1, Q.out i.2)

theorem mean_prod (P : Draw α) (Q : Draw β) (f : α × β → ℝ) :
    (P.prod Q).mean f = P.mean (fun i => Q.mean (fun j => f (i, j))) := by
  change (∑ i : P.Ω × Q.Ω, P.mass i.1 * Q.mass i.2 * f (P.out i.1, Q.out i.2)) = _
  rw [Fintype.sum_prod_type]
  simp only [mean, mul_assoc, mul_sum]

theorem mean_const (P : Draw α) (a : ℝ) : P.mean (fun _ => a) = a := by
  rw [mean, ← sum_mul, P.total, one_mul]

theorem mean_le (P : Draw α) (f : α → ℝ) {a : ℝ} (h : ∀ i, f (P.out i) ≤ a) :
    P.mean f ≤ a := by
  calc
    _ ≤ P.mean (fun _ => a) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h i) (P.nonneg i)
    _ = _ := P.mean_const a

theorem mean_congr (P : Draw α) {f g : α → ℝ} (h : ∀ i, f (P.out i) = g (P.out i)) :
    P.mean f = P.mean g := by
  exact sum_congr rfl fun i _ => congrArg (P.mass i * ·) (h i)

theorem mean_affine (P : Draw α) (a b : ℝ) (f : α → ℝ) :
    P.mean (fun i => a + b * f i) = a + b * P.mean f := by
  simp only [mean, mul_add, sum_add_distrib, ← sum_mul, P.total, one_mul]
  simp only [mul_sum, mul_left_comm]

end Draw

end Cslib.Communication.Hierarchy.AM.Marginals
