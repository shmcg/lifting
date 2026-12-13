/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import CslibFrontier.Init
public import Lifting.SoS.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tensorization of the one-coordinate PSD split

The first split is applied to each slice with the remaining table bits fixed.
The suffix then sees a PSD matrix with an additional Boolean index. Recursing
and reindexing identifies the resulting labels with subsets of the coordinates.
-/

public section

namespace Cslib.Communication.SoS

open Finset Cslib.BitString
open scoped BigOperators

variable {n : ℕ} {R : Type}

-- The new Boolean index records whether the first coordinate occurs in the character.
private noncomputable def prefixSet (n : ℕ) : Bool × Finset (Fin n) ≃ Finset (Fin (n + 1)) :=
  Equiv.ofBijective
    (fun (p : Bool × Finset (Fin n)) =>
      if p.1 then insert 0 (p.2.map (Fin.succEmb n)) else p.2.map (Fin.succEmb n)) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · rintro ⟨b, S⟩ ⟨c, T⟩ heq
      have h0 := Finset.ext_iff.mp heq 0
      have hs (i : Fin n) := Finset.ext_iff.mp heq i.succ
      apply Prod.ext
      · cases b <;> cases c <;> simp at h0 ⊢
      · ext i
        specialize hs i
        cases b <;> cases c <;> simpa using hs
    · simp [Fintype.card_finset, pow_succ, Nat.mul_comm])

private noncomputable def indexSplit (n : ℕ) (R : Type) :
    Finset (Fin (n + 1)) × R ≃ Finset (Fin n) × (Bool × R) :=
  ((prefixSet n).symm.prodCongr (Equiv.refl R)).trans
    (((Equiv.prodComm _ _).prodCongr (Equiv.refl R)).trans (Equiv.prodAssoc _ _ _))

private theorem indexSplit_apply (b : Bool) (S : Finset (Fin n)) (i : R) :
    indexSplit n R (prefixSet n (b, S), i) = (S, b, i) := by
  simp [indexSplit]

private theorem expect_cons {X : Type} [Fintype X] (f : (Fin (n + 1) → X) → ℝ) :
    (𝔼 x, f x) = 𝔼 x : Fin n → X, 𝔼 a, f (Fin.cons a x) := by
  rw [expect_comm, ← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv fun _ => X) _ _ (fun _ => rfl)).symm

private theorem energy_submatrix [Fintype R] {S : Type} [Fintype S]
    (W : Matrix R R ℝ) (e : S ≃ R) :
    (∑ i, ∑ j, (W.submatrix e e i j) ^ 2) = ∑ i, ∑ j, W i j ^ 2 := by
  simp only [Matrix.submatrix_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => Fintype.sum_equiv e _ _ (fun _ => rfl))

private theorem sum_prefixSet (f : Finset (Fin (n + 1)) → ℝ) :
    ∑ S, f S = ∑ b : Bool, ∑ S, f (prefixSet n (b, S)) := by
  rw [← (prefixSet n).sum_comp f, Fintype.sum_prod_type]

private theorem sum_two_prefixSet (f : Finset (Fin (n + 1)) → Finset (Fin (n + 1)) → ℝ) :
    ∑ S, ∑ T, f S T =
      ∑ b : Bool, ∑ c : Bool, ∑ S, ∑ T, f (prefixSet n (b, S)) (prefixSet n (c, T)) := by
  rw [sum_prefixSet]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [sum_prefixSet (n := n)]
  rw [sum_comm]

private theorem label_prefix (w : ℝ) (b e : Bool) (S : Finset (Fin n)) (u : Fin n → Bool) :
    (1 / w) ^ (prefixSet n (b, S)).card * chi ℝ (prefixSet n (b, S)) (Fin.cons e u) =
    coeff w b e * ((1 / w) ^ S.card * chi ℝ S u) := by
  cases b <;> cases e <;> simp [prefixSet, coeff, chi, prod_map, pow_succ] <;> ring

variable {m : ℕ} {w : ℝ}

private theorem selected_cons (b : Fin m) (a : Fin n → Fin m) (e : Bool) (u : Fin n → Bool)
    (g : (Fin (n + 1) → Fin m → Bool) → ℝ) :
    selected (Fin.cons b a) (Fin.cons e u) g =
      selected a u (fun x => 𝔼 y : Fin m → Bool, (if y b = e then (2 : ℝ) else 0) *
        g (Fin.cons y x)) := by
  unfold selected
  rw [expect_cons]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_expect,
    mul_assoc, mul_left_comm]

private theorem eval_prefix (e : Bool) (u : Fin n → Bool) (i j : R)
    (W : Matrix (Finset (Fin n) × Bool × R) (Finset (Fin n) × Bool × R) ℝ) :
    (∑ S : Finset (Fin (n + 1)), ∑ T : Finset (Fin (n + 1)),
      ((1 / w) ^ S.card * chi ℝ S (Fin.cons e u)) *
      ((1 / w) ^ T.card * chi ℝ T (Fin.cons e u)) *
        W.submatrix (indexSplit n R) (indexSplit n R) (S, i) (T, j)) =
    ∑ b : Bool, ∑ c : Bool, coeff w b e * coeff w c e *
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        ((1 / w) ^ S.card * chi ℝ S u) * ((1 / w) ^ T.card * chi ℝ T u) *
          W (S, b, i) (T, c, j) := by
  rw [sum_two_prefixSet]
  simp only [Matrix.submatrix_apply, indexSplit_apply, label_prefix, mul_sum, mul_assoc,
    mul_left_comm, mul_comm]

/-- One-coordinate PSD splittings tensorize without a loss in expected squared
Frobenius norm. The argument also allows matrix-valued inputs to the induction. -/
theorem GramSplit.tensor [NeZero m] (h : GramSplit m w)
    [Fintype R] [DecidableEq R]
    (Q : (Fin n → Fin m → Bool) → Matrix R R ℝ) (hQ : ∀ x, (Q x).PosSemidef) :
    ∃ W, GramRep w Q W := by
  induction n generalizing R with
  | zero =>
    let E := Equiv.uniqueProd R (Finset (Fin 0))
    refine ⟨fun _ => (Q default).submatrix E E, fun _ => (hQ default).submatrix E, ?_, ?_⟩
    · intro a u i j
      have hd : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
      simp [selected, chi, E, hd]
      apply congrArg (fun z => Q z i j)
      exact Subsingleton.elim _ _
    · simp only [energy_submatrix]
      simp
      apply le_of_eq
      apply congrArg (fun z => ∑ i, ∑ j, Q z i j ^ 2)
      exact Subsingleton.elim _ _
  | succ n ih =>
    -- V is indexed by the remaining input and the first address.
    choose V hv hid he using fun x : Fin n → Fin m → Bool =>
      h (fun y => Q (Fin.cons y x)) (fun y => hQ _)
    -- For each such address, tensor the remaining coordinates at matrix index Bool × R.
    choose W hw using fun b : Fin m => ih (fun x => V x b) (fun x => hv x b)
    let E := indexSplit n R
    refine ⟨fun a => (W (a 0) (Fin.tail a)).submatrix E E, ?_, ?_, ?_⟩
    · intro a
      exact ((hw (a 0)).1 (Fin.tail a)).submatrix E
    · intro a u i j
      rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail u]
      simp only [Fin.cons_zero, Fin.tail_cons, E, eval_prefix, selected_cons]
      simp_rw [(hw (a 0)).2.1, ← hid]
      simp only [selected, mul_sum, expect_sum_comm, mul_expect, mul_assoc, mul_left_comm]
    · simp only [energy_submatrix]
      rw [expect_cons, expect_comm, expect_cons (n := n) (X := Fin m → Bool)]
      simp only [Fin.cons_zero, Fin.tail_cons]
      refine le_trans (expect_le_expect fun b _ => (hw b).2.2) ?_
      rw [expect_comm]
      exact expect_le_expect fun x _ => he x

end Cslib.Communication.SoS
