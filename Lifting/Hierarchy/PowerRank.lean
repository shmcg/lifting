/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import Lifting.Hierarchy.Degeneration
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Interpolating tensor powers

The deformation `tensor + t • remainder` has rank at most `m+1` for every
nonzero parameter. Each entry of its `n`th tensor power has degree at most
`n` in the parameter. Interpolating at zero therefore gives a decomposition
of the undeformed power into at most `(n+1) * (m+1)^n` pure tensors.
-/

@[expose] public section

namespace Cslib.Communication.Hierarchy.Degeneration

open Finset
open scoped Classical

variable {K : Type} [Field K] {m n : ℕ}

section Interpolation

open Polynomial

/-- The interpolation weights are independent of all entries of the tensor. -/
private theorem interpolate (t : Fin (n + 1) → K) (ht : Function.Injective t) :
    ∃ w : Fin (n + 1) → K, ∀ a b : Fin n → K,
      (∏ i, a i) = ∑ j, w j * ∏ i, (a i + t j * b i) := by
  let L (j : Fin (n + 1)) : K[X] :=
    ∏ k ∈ univ.erase j, C ((t j - t k)⁻¹) * (X - C (t k))
  have hdeg (j : Fin (n + 1)) : (L j).natDegree ≤ n := by
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ univ.erase j, (1 : ℕ) :=
        sum_le_sum fun k _ => natDegree_mul_le.trans (by simp)
      _ = _ := by simp [card_erase_of_mem]
  have hL (i j : Fin (n + 1)) : eval (t i) (L j) = if i = j then 1 else 0 := by
    simp only [L, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
    split
    · subst i
      refine prod_eq_one fun k hk => inv_mul_cancel₀ ?_
      exact sub_ne_zero.mpr (ht.ne (mem_erase.mp hk).1.symm)
    · rename_i hij
      exact prod_eq_zero (mem_erase.mpr ⟨hij, mem_univ _⟩) (by simp)
  refine ⟨fun j => eval 0 (L j), fun a b => ?_⟩
  let P : K[X] := ∏ i, (C (a i) + X * C (b i))
  let Q : K[X] := ∑ j, L j * C (eval (t j) P)
  have hP : P.natDegree ≤ n := by
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℕ) := by
        refine sum_le_sum fun i _ => (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · simp
        · exact natDegree_mul_le.trans (by simp)
      _ = _ := by simp
  have hQ : Q.natDegree ≤ n := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le.trans ?_
    simpa using hdeg j
  have hPQ : P = Q := by
    apply eq_of_natDegree_lt_card_of_eval_eq P Q ht
    · intro i
      simp [Q, eval_finsetSum, hL, ite_mul]
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (max_le hP hQ)
  simpa only [Q, P, eval_prod, eval_finsetSum, eval_mul, eval_add, eval_X, eval_C,
    zero_mul, add_zero] using congrArg (eval 0) hPQ

end Interpolation

/-- Basis indices of the tensor power. -/
abbrev PowerIndex (m n : ℕ) := Fin n → Fin (m + 1)

/-- Entries in the standard bases, with the three groups of indices ordered
as left input, right input and output. -/
def tensorPower (K : Type) [Field K] (m n : ℕ) (x y z : PowerIndex m n) : K :=
  ∏ i, tensor (Pi.single (x i) 1) (Pi.single (y i) 1) (z i)

/-- A sum of `r` pure tensors in coordinates. Zero summands are allowed. -/
def PowerRankAtMost (K : Type) [Field K] (m n r : ℕ) : Prop :=
  ∃ A B C : Fin r → PowerIndex m n → K,
    ∀ x y z, tensorPower K m n x y z = ∑ i, A i x * B i y * C i z

/-- A uniform decomposition of the `n`th tensor power using `n+1` distinct
nonzero values of the parameter. This works in every characteristic. -/
theorem power_rank_bound (m n : ℕ) (t : Fin (n + 1) → K) (ht : Function.Injective t)
    (ht0 : ∀ j, t j ≠ 0) : PowerRankAtMost K m n ((n + 1) * (m + 1) ^ n) := by
  obtain ⟨w, hw⟩ := interpolate t ht
  choose a b c h using fun j => rank_bound_off_zero m (t j) (ht0 j)
  let A (q : Fin (n + 1) × PowerIndex m n) (x : PowerIndex m n) :=
    w q.1 * ∏ i, a q.1 (q.2 i) (Pi.single (x i) 1)
  let B (q : Fin (n + 1) × PowerIndex m n) (y : PowerIndex m n) :=
    ∏ i, b q.1 (q.2 i) (Pi.single (y i) 1)
  let C (q : Fin (n + 1) × PowerIndex m n) (z : PowerIndex m n) :=
    ∏ i, c q.1 (q.2 i) (z i)
  let e : Fin (n + 1) × PowerIndex m n ≃ Fin ((n + 1) * (m + 1) ^ n) :=
    Fintype.equivFinOfCardEq (by simp [PowerIndex])
  refine ⟨A ∘ e.symm, B ∘ e.symm, C ∘ e.symm, fun x y z => ?_⟩
  rw [← Fintype.sum_equiv e (fun q => A q x * B q y * C q z) _ (by simp), Fintype.sum_prod_type]
  let u (i : Fin n) : Vec m K := Pi.single (x i) 1
  let v (i : Fin n) : Vec m K := Pi.single (y i) 1
  refine (hw (fun i => tensor (u i) (v i) (z i))
    (fun i => remainder (u i) (v i) (z i))).trans ?_
  refine sum_congr rfl fun j _ => ?_
  have hf (i : Fin n) := congrFun (h j (u i) (v i)) (z i)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hf
  simp_rw [hf]
  rw [Fintype.prod_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [A, B, C, u, v, prod_mul_distrib, mul_assoc]

/-- The `n+1` points may be obtained by translating any `n+2` distinct elements. -/
private theorem power_rank_bound_of_embedding (m n : ℕ) (e : Fin (n + 2) ↪ K) :
    PowerRankAtMost K m n ((n + 1) * (m + 1) ^ n) := by
  refine power_rank_bound m n (fun i => e i.succ - e 0) ?_ ?_
  · exact sub_left_injective.comp (e.injective.comp (Fin.succ_injective _))
  · exact fun i => sub_ne_zero.mpr (e.injective.ne (Fin.succ_ne_zero i))

/-- The finite field bound only needs the field size to exceed `n+1`. -/
theorem power_rank_bound_finite [Fintype K] (m n : ℕ) (h : n + 2 ≤ Fintype.card K) :
    PowerRankAtMost K m n ((n + 1) * (m + 1) ^ n) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (n + 2)) ≤ Fintype.card K by simpa using h)
  exact power_rank_bound_of_embedding m n e

/-- In particular, one may fix any infinite extension field in characteristic two. -/
theorem power_rank_bound_infinite (K : Type) [Field K] [Infinite K] (m n : ℕ) :
    PowerRankAtMost K m n ((n + 1) * (m + 1) ^ n) := by
  exact power_rank_bound_of_embedding m n
    ⟨fun i => Infinite.natEmbedding K i.val,
      (Infinite.natEmbedding K).injective.comp Fin.val_injective⟩

end Cslib.Communication.Hierarchy.Degeneration
