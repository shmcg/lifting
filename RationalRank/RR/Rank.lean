import RR.Base
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Linear algebra for support certificates

The argument uses the same dimension bound twice. First nonzero entries give
a triangular family of columns. On the row side a successful query strictly
increases the dimension of the space vanishing outside the known ones.
-/

noncomputable section

namespace RR

open Module

section Products

variable {𝕜 α : Type} [Field 𝕜] [Fintype α]

private def gens (V : Submodule 𝕜 (α → 𝕜)) (i : Fin (finrank 𝕜 V)) : α → 𝕜 :=
  (finBasis 𝕜 V i).val

private lemma gens_span (V : Submodule 𝕜 (α → 𝕜)) :
    Submodule.span 𝕜 (Set.range (gens V)) = V := by
  have h := congrArg (Submodule.map V.subtype) (finBasis 𝕜 V).span_eq
  rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at h
  exact h

/-- Span of pointwise products of basis elements. -/
def pairSpace (V W : Submodule 𝕜 (α → 𝕜)) : Submodule 𝕜 (α → 𝕜) :=
  Submodule.span 𝕜 (Set.range (fun i : Fin (finrank 𝕜 V) × Fin (finrank 𝕜 W) =>
    gens V i.1 * gens W i.2))

lemma pairSpace_dim (V W : Submodule 𝕜 (α → 𝕜)) :
    finrank 𝕜 (pairSpace V W) ≤ finrank 𝕜 V * finrank 𝕜 W := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using!
    (finrank_range_le_card (R := 𝕜) (fun i : Fin (finrank 𝕜 V) × Fin (finrank 𝕜 W) =>
      gens V i.1 * gens W i.2))

lemma mul_mem_pairSpace {V W : Submodule 𝕜 (α → 𝕜)}
    {x y : α → 𝕜} (hx : x ∈ V) (hy : y ∈ W) : x * y ∈ pairSpace V W := by
  rw [← gens_span V] at hx
  rw [← gens_span W] at hy
  refine Submodule.span_induction₂ (p := fun a b _ _ => a * b ∈ pairSpace V W)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨(i, j), rfl⟩
  · intro y hy
    rw [zero_mul]
    exact Submodule.zero_mem _
  · intro x hx
    rw [mul_zero]
    exact Submodule.zero_mem _
  · intro x y z _ _ _ a b
    rw [add_mul]
    exact Submodule.add_mem _ a b
  · intro x y z _ _ _ a b
    rw [mul_add]
    exact Submodule.add_mem _ a b
  · intro r x y _ _ a
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r a
  · intro r x y _ _ a
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r a

/-- Space containing all products of at most `u` factors from `V`, if `1 ∈ V`. -/
def products (V : Submodule 𝕜 (α → 𝕜)) : ℕ → Submodule 𝕜 (α → 𝕜)
  | 0 => Submodule.span 𝕜 {1}
  | u+1 => pairSpace V (products V u)

theorem products_dim (V : Submodule 𝕜 (α → 𝕜)) (u : ℕ) :
    finrank 𝕜 (products V u) ≤ (finrank 𝕜 V) ^ u := by
  induction u with
  | zero =>
    classical
    rw [pow_zero, products]
    simpa using finrank_span_le_card (R := 𝕜) ({1} : Set (α → 𝕜))
  | succ u ih =>
    rw [products, pow_succ']
    exact (pairSpace_dim _ _).trans (Nat.mul_le_mul_left _ ih)

theorem products_mul {V : Submodule 𝕜 (α → 𝕜)} {u : ℕ} {x y : α → 𝕜}
    (hx : x ∈ V) (hy : y ∈ products V u) :
    x * y ∈ products V (u+1) := by
  rw [products]
  exact mul_mem_pairSpace hx hy

theorem products_mono {V : Submodule 𝕜 (α → 𝕜)} (h : 1 ∈ V) :
    Monotone (products V) := by
  apply monotone_nat_of_le_succ
  intro u x hx
  simpa only [one_mul] using products_mul h hx

theorem prod_mem_products {V : Submodule 𝕜 (α → 𝕜)} {I : Type} (s : Finset I) (x : I → α → 𝕜)
    (hx : ∀ i ∈ s, x i ∈ V) : ∏ i ∈ s, x i ∈ products V s.card := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, products]
    exact Submodule.subset_span (Set.mem_singleton _)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    exact products_mul (hx _ (Finset.mem_insert_self _ _))
      (ih (fun i hi => hx _ (Finset.mem_insert_of_mem hi)))

end Products

section Triangular

variable {𝕜 α I β : Type} [Field 𝕜] [Fintype α] [Fintype I] [LinearOrder β]

/-- A dimension bound for simultaneous first nonzero positions.
Ties in the ordering are allowed if the corresponding off-diagonal entries vanish. -/
theorem triangular_card (V : Submodule 𝕜 (α → 𝕜)) (e : I → β) (p : I → α)
    (v : I → α → 𝕜) (hv : ∀ i, v i ∈ V) (hnz : ∀ i, v i (p i) ≠ 0)
    (hz : ∀ i j, i ≠ j → e i ≤ e j → v j (p i) = 0) :
    Fintype.card I ≤ finrank 𝕜 V := by
  classical
  let w : I → V := fun i => ⟨v i, hv i⟩
  suffices h : LinearIndependent 𝕜 w from h.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  by_contra hk
  let s := Finset.univ.filter fun i => g i ≠ 0
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s e
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  have h := congrArg (fun z : α → 𝕜 => z (p i)) (congrArg V.subtype hg)
  simp only [map_sum, map_smul, map_zero, Submodule.subtype_apply, w, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  rw [Finset.sum_eq_single i] at h
  · exact (mul_ne_zero (Finset.mem_filter.mp hi).2 (hnz i)) h
  · intro j hj hji
    by_cases hgj : g j = 0
    · rw [hgj, zero_mul]
    · rw [hz i j (Ne.symm hji) (hmin j (Finset.mem_filter.mpr ⟨hj, hgj⟩)), mul_zero]
  · exact fun hi => (hi (Finset.mem_univ _)).elim

end Triangular

open Finset
variable {𝔽 : Type} [Field 𝔽] {ι : Type} [Fintype ι] [DecidableEq ι] {f : Finset ι → Bool} {K : ℕ}

omit [Fintype ι] in
/-- Two different minimal changes have an intersection that is not a change. -/
private theorem minimal_inter {W A B : Finset ι} (ha : Minimal f W A) (hb : Minimal f W B)
    (hne : A ≠ B) : f ((W ∪ A) ∩ (W ∪ B)) = f W := by
  rw [← Finset.union_inter_distrib_left]
  by_cases h : A ∩ B = A
  · exact hb.2 _ (Finset.ssubset_iff_subset_ne.mpr
      ⟨inter_subset_right, fun h' => hne (h.symm.trans h')⟩)
  · exact ha.2 _ (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, h⟩)

/-- The submatrix indexed by minimal changes has diagonal support. -/
theorem minChanges_card (w : Witness 𝔽 f K) (W : Finset ι) :
    (minChanges f W).card ≤ 2 ^ K := by
  let M := w.M (!f W)
  let p : ↥(minChanges f W) → Finset ι := fun A => W ∪ A.val
  refine le_trans ?_ (w.bound (!f W))
  rw [← Matrix.finrank_span_range_col, ← Fintype.card_coe]
  apply triangular_card _ (fun _ => (0 : ℕ)) p (fun A => M.col (p A))
  · exact fun A => Submodule.subset_span ⟨p A, rfl⟩
  · intro A
    apply (w.spec (!f W) _ _).mpr
    rw [Finset.inter_self]
    exact Bool.eq_not_of_ne (mem_minChanges.mp A.property).1.2
  · intro A B hne _
    by_contra hnz
    have he := (w.spec (!f W) (p A) (p B)).mp hnz
    have h := minimal_inter (mem_minChanges.mp A.property) (mem_minChanges.mp B.property)
      (fun h => hne (Subtype.ext h))
    exact (Bool.not_eq_self _).mp (he.symm.trans h)


section CommonSpan

variable {α : Type}

private def commonSpan (S : Bool → Submodule 𝔽 (α → 𝔽)) :=
  (S false ⊔ S true) ⊔ Submodule.span 𝔽 ({1} : Set (α → 𝔽))

private lemma one_commonSpan (S : Bool → Submodule 𝔽 (α → 𝔽)) :
    1 ∈ commonSpan S :=
  Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

private lemma mem_commonSpan (S : Bool → Submodule 𝔽 (α → 𝔽)) (c : Bool)
    {x : α → 𝔽} (hx : x ∈ S c) : x ∈ commonSpan S := by
  apply Submodule.mem_sup_left
  cases c with
  | false => exact Submodule.mem_sup_left hx
  | true => exact Submodule.mem_sup_right hx

variable [Fintype α]

private lemma dim_sup (V W : Submodule 𝔽 (α → 𝔽)) :
    finrank 𝔽 (V ⊔ W : Submodule 𝔽 (α → 𝔽)) ≤ finrank 𝔽 V + finrank 𝔽 W := by
  rw [← V.finrank_sup_add_finrank_inf_eq W]
  exact Nat.le_add_right _ _

private lemma commonSpan_dim (S : Bool → Submodule 𝔽 (α → 𝔽))
    (h : ∀ c, finrank 𝔽 (S c) ≤ 2^K) (u : ℕ) :
    finrank 𝔽 (products (commonSpan S) u) ≤ 2 ^ ((K+2)*u) := by
  classical
  apply (products_dim _ _).trans
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have h1 : finrank 𝔽 (Submodule.span 𝔽 ({1} : Set (α → 𝔽))) ≤ 1 := by
    simpa using finrank_span_le_card (R := 𝔽) ({1} : Set (α → 𝔽))
  have h2 : 0 < 2 ^ K := by positivity
  unfold commonSpan
  apply (dim_sup _ _).trans
  rw [pow_add, show 2^2 = 4 by decide]
  have h3 := dim_sup (S false) (S true)
  have ht := h true
  have hf := h false
  omega

end CommonSpan

private def rows (w : Witness 𝔽 f K) (c : Bool) :=
  Submodule.span 𝔽 (Set.range (w.M c).row)

private def cols (w : Witness 𝔽 f K) (c : Bool) :=
  Submodule.span 𝔽 (Set.range (w.M c).col)

/-- Space for query certificates. -/
def rowSpace (w : Witness 𝔽 f K) (u : ℕ) :=
  products (commonSpan (rows w)) u

/-- Space for witness labels. -/
def columnSpace (w : Witness 𝔽 f K) (u : ℕ) :=
  products (commonSpan (cols w)) u

theorem rowSpace_dim (w : Witness 𝔽 f K) (u : ℕ) :
    finrank 𝔽 (rowSpace w u) ≤ 2 ^ ((K+2)*u) :=
  commonSpan_dim _ (fun c => by
    unfold rows
    rw [Matrix.finrank_span_range_row]
    exact w.bound c) u

theorem columnSpace_dim (w : Witness 𝔽 f K) (u : ℕ) :
    finrank 𝔽 (columnSpace w u) ≤ 2 ^ ((K+2)*u) :=
  commonSpan_dim _ (fun c => by
    unfold cols
    rw [Matrix.finrank_span_range_col]
    exact w.bound c) u


theorem rowSpace_one (w : Witness 𝔽 f K) : (1 : Finset ι → 𝔽) ∈ rowSpace w 0 := by
  rw [rowSpace, products]
  exact Submodule.subset_span (Set.mem_singleton _)

theorem rowSpace_mono (w : Witness 𝔽 f K) : Monotone (rowSpace w) :=
  products_mono (one_commonSpan _)

theorem rowSpace_mul {w : Witness 𝔽 f K} {u : ℕ} {v : Finset ι → 𝔽} (c : Bool)
    (X : Finset ι) (h : v ∈ rowSpace w u) :
    (w.M c).row X * v ∈ rowSpace w (u+1) := by
  apply products_mul _ h
  exact mem_commonSpan (rows w) c (Submodule.subset_span ⟨X, rfl⟩)

theorem columnSpace_mem (w : Witness 𝔽 f K) (c : Bool) (U : Finset ι) {n u : ℕ}
    (A : Fin n → Finset ι) (h : n+1 ≤ u) :
    (w.M c).col U * (∏ i, (w.M (!c)).col (U ∪ A i)) ∈ columnSpace w u := by
  apply products_mono (one_commonSpan _) h
  apply products_mul
  · exact mem_commonSpan (cols w) c (Submodule.subset_span ⟨U, rfl⟩)
  · have hm := prod_mem_products (V := commonSpan (cols w)) univ
      (fun i => (w.M (!c)).col (U ∪ A i))
      (fun i _ => mem_commonSpan (cols w) (!c) (Submodule.subset_span ⟨U ∪ A i, rfl⟩))
    simpa only [card_univ, Fintype.card_fin] using hm

/-- Taking an intersection-preserving restriction cannot increase the support rank. -/
def Witness.submatrix {κ : Type} [Fintype κ] [DecidableEq κ] (w : Witness 𝔽 f K)
    (φ : Finset κ → Finset ι) (hφ : ∀ A B, φ (A ∩ B) = φ A ∩ φ B) :
    Witness 𝔽 (f ∘ φ) K where
  M c := (w.M c).submatrix φ φ
  spec c X Y := by
    rw [Matrix.submatrix_apply, w.spec, Function.comp_apply, hφ]
  bound c := ((w.M c).rank_submatrix_le φ φ).trans (w.bound c)

/-- Swap the two support matrices. -/
def Witness.flip (w : Witness 𝔽 f K) : Witness 𝔽 (fun X => !(f X)) K where
  M c := w.M (!c)
  spec c X Y := by
    rw [w.spec]
    cases c <;> cases f (X ∩ Y) <;> decide
  bound c := w.bound (!c)

end RR
