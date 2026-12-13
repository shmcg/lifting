/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import Lifting.Hierarchy.Formula
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# A degeneration whose zero fiber contains inner product

The bilinear map `tensor` has a degeneration with only `m+1` products of
linear forms, though the map at the leading coefficient is harder. Over the
Boolean ring of two elements its zero fiber contains the complement of inner
product via local substitutions. The cancellation identity works over an
arbitrary commutative ring, including a polynomial ring in characteristic two.
-/

@[expose] public section

namespace Cslib.Communication.Hierarchy.Degeneration

open Finset
open scoped Classical

variable {m : ℕ} {R : Type} [CommRing R]

/-- Coordinates with one distinguished entry, indexed by zero. -/
abbrev Vec (m : ℕ) (R : Type) := Fin (m + 1) → R

/-- A scalar product in coordinate zero, with the remaining coordinates
recording the products of the left entries by the first right entry. -/
def tensor (x y : Vec m R) : Vec m R :=
  Fin.cons (∑ i, x i * y i) fun i => x i.succ * y 0

/-- Zero padding restricts the zero test to the complement of inner product. -/
theorem zero_iff_not_ip (x y : Word m) :
    tensor (Fin.cons false x) (Fin.cons false y) = 0 ↔ ¬ip m x y := by
  have h : tensor (Fin.cons false x) (Fin.cons false y) =
      (Fin.cons (∑ i, x i * y i) (fun _ : Fin m => false) : Word (m + 1)) := by
    funext i
    cases i using Fin.cases <;> simp [tensor, Fin.sum_univ_succ, Bool.mul_eq_and, show (0 : Bool) = false from rfl]
  rw [h]
  unfold ip
  cases (∑ i, x i * y i) with
  | false =>
    refine iff_of_true ?_ (by decide)
    funext i
    cases i using Fin.cases <;> rfl
  | true => exact iff_of_false (fun he => (by decide : true ≠ false) (congrFun he 0)) (by decide)

/-- Any such zero-fiber protocol restricts to the corresponding IP protocol. -/
theorem ip_of_zero_protocol {k t : ℕ}
    (h : S k t (fun x y : Word (m + 1) => tensor x y = 0)) : P k t (ip m) :=
  (h.pull (fun x : Word m => Fin.cons false x)
    (fun y : Word m => Fin.cons false y)).congr zero_iff_not_ip

/-- The coefficient of degree two in the degeneration. -/
def remainder (x y : Vec m R) : Vec m R :=
  Fin.cons 0 fun i => x i.succ * y i.succ

/-- Left factors of the rank-one terms. -/
def left (m : ℕ) (t : R) : Fin (m + 1) → (Vec m R →ₗ[R] R) :=
  Fin.cons (t • LinearMap.proj 0 - ∑ i : Fin m, LinearMap.proj i.succ)
    fun i => LinearMap.proj i.succ

/-- Right factors of the rank-one terms. -/
def right (m : ℕ) (t : R) : Fin (m + 1) → (Vec m R →ₗ[R] R) :=
  Fin.cons (LinearMap.proj 0) fun i => LinearMap.proj 0 + t • LinearMap.proj i.succ

/-- The output vectors are the coordinate vectors `e₀` and `e₀ + t eᵢ`. -/
def output (m : ℕ) (t : R) : Fin (m + 1) → Vec m R :=
  Fin.cons (fun j => if j = 0 then 1 else 0) fun i j =>
    (if j = 0 then 1 else 0) + (if j = i.succ then t else 0)

/-- An explicit sum of `m+1` rank-one tensors. The constant terms cancel,
and the coefficient of degree one is the original tensor. -/
theorem degeneration_identity (t : R) (x y : Vec m R) :
    (∑ i, (left m t i x * right m t i y) • output m t i) =
      t • tensor x y + (t ^ 2) • remainder x y := by
  funext j
  rw [Fin.sum_univ_succ]
  cases j using Fin.cases with
  | zero =>
    simp [left, right, output, tensor, remainder, Fin.sum_univ_succ,
      LinearMap.sum_apply, Ne.symm (Fin.succ_ne_zero _), mul_add, sum_add_distrib]
    rw [← sum_mul, mul_sum]
    ring_nf
  | succ j =>
    simp [left, right, output, tensor, remainder, mul_ite]
    ring_nf

/-- Any nonzero value of the deformation parameter gives a sum of `m+1`
products of two linear forms after dividing by the parameter. -/
theorem rank_bound_off_zero {K : Type} [Field K] (m : ℕ) (t : K) (ht : t ≠ 0) :
    ∃ (a b : Fin (m + 1) → (Vec m K →ₗ[K] K)) (w : Fin (m + 1) → Vec m K),
      ∀ x y, tensor x y + t • remainder x y = ∑ i, (a i x * b i y) • w i := by
  refine ⟨left m t, right m t, fun i => t⁻¹ • output m t i, fun x y => ?_⟩
  have h := congrArg (t⁻¹ • ·) (degeneration_identity t x y)
  rw [smul_sum, smul_add, inv_smul_smul₀ ht, pow_two, mul_smul,
    inv_smul_smul₀ ht] at h
  exact h.symm.trans (sum_congr rfl fun i _ => smul_comm _ _ _)

private def e (i : Fin (m + 1)) : Vec m R := fun j => if j = i then 1 else 0

private theorem tensor_right_zero (x : Vec m R) : tensor x (e 0) = x := by
  funext j
  cases j using Fin.cases <;> simp [tensor, e, mul_ite]

private theorem tensor_right_succ (x : Vec m R) (i : Fin m) :
    tensor x (e i.succ) = x i.succ • e 0 := by
  funext j
  cases j using Fin.cases <;> simp [tensor, e, mul_ite, Ne.symm (Fin.succ_ne_zero i)]

section Field

variable {K : Type} [Field K]

/-- A functional nonzero on the first coordinate contracts the output
to a scalar bilinear form of full rank. -/
private theorem contraction_injective (l : Vec m K →ₗ[K] K) (hl : l (e 0) ≠ 0)
    {x x' : Vec m K} (h : ∀ y, l (tensor x y) = l (tensor x' y)) : x = x' := by
  have htail (i : Fin m) : x i.succ = x' i.succ := by
    have ht := h (e i.succ)
    simp only [tensor_right_succ, map_smul, smul_eq_mul] at ht
    exact mul_right_cancel₀ hl ht
  have hhead := h (e 0)
  simp only [tensor_right_zero] at hhead
  have hdiff : x - x' = (x 0 - x' 0) • e 0 := by
    funext j
    cases j using Fin.cases <;> simp [e, htail]
  have heq := congrArg l hdiff
  rw [map_sub, hhead, sub_self, map_smul, smul_eq_mul] at heq
  have hzero := sub_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_right hl)
  funext j
  exact Fin.cases hzero htail j

/-- Select a basis among the output vectors. A coordinate of this basis
nonzero on the first unit vector kills at least `m` terms. -/
private theorem choose_coordinate {ι : Type} [Fintype ι] (w : ι → Vec m K)
    (hw : Submodule.span K (Set.range w) = ⊤) :
    ∃ l : Vec m K →ₗ[K] K, l (e 0) ≠ 0 ∧ m ≤ Fintype.card {i // l (w i) = 0} := by
  classical
  obtain ⟨B, hsub, hspan, hind⟩ := exists_linearIndependent K (Set.range w)
  let := ((Set.finite_range w).subset hsub).fintype
  have hsp : ⊤ ≤ Submodule.span K (Set.range (fun b : B => b.val)) := by
    have heq : Set.range (fun b : B => b.val) = B := by ext v; simp
    rw [heq, hspan, hw]
  let β := Module.Basis.mk hind hsp
  have hsize : Fintype.card B = m + 1 := by
    rw [← Module.finrank_eq_card_basis β, Module.finrank_pi, Fintype.card_fin]
  obtain ⟨j, hj⟩ : ∃ j, β.coord j (e 0) ≠ 0 := by
    by_contra! hn
    have hz : β.repr (e 0) = 0 := by ext j; exact hn j
    have : (e (m := m) 0 : Vec m K) = 0 := β.repr.injective (hz.trans (map_zero _).symm)
    simpa [e] using congrFun this 0
  refine ⟨β.coord j, hj, ?_⟩
  choose a ha using fun b : B => hsub b.property
  have hkill (b : B) (hb : b ≠ j) : β.coord j (w (a b)) = 0 := by
    rw [ha]
    rw [← show β b = b.val from Module.Basis.mk_apply hind hsp b]
    simp [Module.Basis.coord_apply, hb]
  let send : {b : B // b ≠ j} → {i // β.coord j (w i) = 0} :=
    fun b => ⟨a b.val, hkill b.val b.property⟩
  have hinj : Function.Injective send := by
    intro b c h
    have ha' : a b.val = a c.val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext ((ha _).symm.trans ((congrArg w ha').trans (ha _))))
  have hle := Fintype.card_le_of_injective send hinj
  rw [Fintype.card_subtype_compl (fun b : B => b = j), Fintype.card_subtype_eq,
    hsize] at hle
  exact hle

/-- Every exact bilinear decomposition needs at least `2m+1` products.
The output vectors span because setting the right input to the first
unit vector gives the identity. Contracting the output kills `m` terms
and leaves at least `m+1` independent left coordinates. -/
theorem rank_lower {ι : Type} [Fintype ι] (a b : ι → (Vec m K →ₗ[K] K))
    (w : ι → Vec m K) (h : ∀ x y, tensor x y = ∑ i, (a i x * b i y) • w i) :
    2 * m + 1 ≤ Fintype.card ι := by
  have hw : Submodule.span K (Set.range w) = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro x
    rw [← tensor_right_zero x, h]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨l, hl, hkill⟩ := choose_coordinate w hw
  let A : Vec m K →ₗ[K] ({i // l (w i) ≠ 0} → K) := LinearMap.pi fun i => a i.val
  have hinj : Function.Injective A := by
    intro x x' heq
    apply contraction_injective l hl
    intro y
    rw [h, h, map_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul]
    by_cases hi : l (w i) = 0
    · rw [hi, smul_zero, smul_zero]
    · have hei : a i x = a i x' := congrFun heq ⟨i, hi⟩
      rw [hei]
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Fintype.card_fin, Module.finrank_pi,
    Fintype.card_subtype_compl (fun i => l (w i) = 0)] at hdim
  omega

end Field

/-- The displayed coordinates give the matching exact upper bound, with
`m+1` products for the first coordinate and `m` more for the tail. -/
theorem rank_upper (m : ℕ) (R : Type) [CommRing R] :
    ∃ (a b : Fin (m + 1) ⊕ Fin m → (Vec m R →ₗ[R] R))
      (w : Fin (m + 1) ⊕ Fin m → Vec m R),
      ∀ x y, tensor x y = ∑ i, (a i x * b i y) • w i := by
  refine ⟨Sum.elim LinearMap.proj (fun i => LinearMap.proj i.succ),
    Sum.elim LinearMap.proj (fun _ => LinearMap.proj 0),
    Sum.elim (fun _ => e 0) (fun i => e i.succ), fun x y => ?_⟩
  rw [Fintype.sum_sum_type]
  funext j
  cases j using Fin.cases <;> simp [tensor, e, mul_ite, Ne.symm (Fin.succ_ne_zero _)]

end Cslib.Communication.Hierarchy.Degeneration
