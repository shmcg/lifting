/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.MomentBasic
import Lifting.Hierarchy.MomentColor

/-!
# Multiplication on a flat Boolean moment matrix

The short rows span, and symmetry lets us test equality using only short columns.
Consequently inserting a vertex into a short row induces an operator on the row
space. Testing two insertions against a short column shows that the operators
commute and are idempotent. All the arguments work over arbitrary fields.
-/

public section

namespace Cslib.Communication.Hierarchy

variable {V F : Type} [DecidableEq V] [Field F] {μ : Finset V → F} {d : ℕ}

private abbrev Short (V : Type) (d : ℕ) := {A : Faces V d // A.val.card < d}

private def ins (v : V) (A : Short V d) : Faces V d :=
  ⟨insert v A.val.val, (Finset.card_insert_le _ _).trans A.property⟩

private noncomputable abbrev Rows (μ : Finset V → F) (d : ℕ) :=
  Submodule.span F (moment μ d d '' {B | B.val.card < d})

private noncomputable def gen (μ : Finset V → F) (A : Short V d) : Rows μ d :=
  ⟨moment μ d d A.val, Submodule.subset_span ⟨A.val, A.property, rfl⟩⟩

private noncomputable def evalRows (μ : Finset V → F) (e : Short V d → Faces V d) :
    Rows μ d →ₗ[F] (Short V d → F) where
  toFun z A := z.val (e A)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem ext_rows {E : Type} [AddCommGroup E] [Module F E]
    {L R : Rows μ d →ₗ[F] E} (h : ∀ A, L (gen μ A) = R (gen μ A)) :
    L = R := by
  apply LinearMap.ext
  rintro ⟨x, hx⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h ⟨A, hA⟩
  | zero =>
    change L 0 = R 0
    simp
  | add x y hx hy ihx ihy =>
    change L (⟨x, hx⟩ + ⟨y, hy⟩) = R (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, ihx, ihy]
  | smul c x hx ih =>
    change L (c • (⟨x, hx⟩ : Rows μ d)) = R (c • (⟨x, hx⟩ : Rows μ d))
    rw [map_smul, map_smul, ih]

/-- If the short rows span, then the short columns separate row vectors. -/
private theorem short_columns (hs : ∀ A : Faces V d, moment μ d d A ∈ Rows μ d) :
    (evalRows μ (d := d) Subtype.val).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  obtain ⟨s, _, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun F).mp z.property
  let ψ : (Faces V d → F) →ₗ[F] F :=
    ∑ i : s, c i • LinearMap.proj i.val
  have hψ (A : Faces V d) : ψ (moment μ d d A) = z.val A := by
    rw [← hc]
    simp only [ψ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [moment, Matrix.of_apply, Finset.union_comm A.val]
  have hvan : Rows μ d ≤ ψ.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A, hA, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hψ]
    exact congrFun hz ⟨A, hA⟩
  apply Subtype.ext
  funext A
  rw [← hψ]
  exact hvan (hs A)

/-- Inserting a vertex on a short row is dual to doing so on a short column. -/
private theorem multiplication (hs : ∀ A : Faces V d, moment μ d d A ∈ Rows μ d) :
    ∃ X : V → Module.End F (Rows μ d),
      (∀ v A, X v (gen μ A) = ⟨moment μ d d (ins v A), hs _⟩) ∧
      ∀ v z (B : Short V d), (X v z).val B.val = z.val (ins v B) := by
  let e := evalRows μ (d := d) Subtype.val
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective e (short_columns hs)
  let X (v : V) := L.comp (evalRows μ (ins v))
  have hgen (v : V) (A : Short V d) : X v (gen μ A) = ⟨moment μ d d (ins v A), hs _⟩ := by
    let z : Rows μ d := ⟨moment μ d d (ins v A), hs _⟩
    have he : evalRows μ (ins v) (gen μ A) = e z := by
      funext B
      change μ (A.val.val ∪ insert v B.val.val) = μ (insert v A.val.val ∪ B.val.val)
      rw [Finset.union_insert, Finset.insert_union]
    change L (evalRows μ (ins v) (gen μ A)) = z
    rw [he]
    exact LinearMap.congr_fun hL z
  refine ⟨X, hgen, fun v z B => ?_⟩
  have hdual : e.comp (X v) = evalRows μ (ins v) := by
    apply ext_rows
    intro A
    rw [LinearMap.comp_apply, hgen]
    funext C
    change μ (insert v A.val.val ∪ C.val.val) = μ (A.val.val ∪ insert v C.val.val)
    rw [Finset.union_insert, Finset.insert_union]
  exact congrFun (LinearMap.congr_fun hdual z) B

private theorem operator_ext (hs : ∀ A : Faces V d, moment μ d d A ∈ Rows μ d)
    {L R : Module.End F (Rows μ d)}
    (h : ∀ A B : Short V d, (L (gen μ A)).val B.val = (R (gen μ A)).val B.val) :
    L = R := by
  apply ext_rows
  intro A
  apply (LinearMap.ker_eq_bot.mp (short_columns hs))
  exact funext (h A)

private theorem row_dimension [Fintype V] (μ : Finset V → F) (d : ℕ) :
    Module.finrank F (Rows μ d) ≤ (moment μ d (2*d)).rank := by
  let e : Faces V d → Faces V (2*d) := fun A => ⟨A.val, A.property.trans (by omega)⟩
  have h : (moment μ d d).rank ≤ (moment μ d (2*d)).rank :=
    (moment μ d (2*d)).rank_submatrix_le id e
  rw [← Matrix.finrank_span_range_row] at h
  exact (Submodule.finrank_mono (Submodule.span_mono (Set.image_subset_range _ _))).trans h

/-- A moment matrix with spanning short rows colors the graph with at
most its rank many colors. The singleton moments ensure each projector
is nonzero, and forbidden moments make adjacent projectors annihilate. -/
theorem color_of_moment_span [Fintype V] (hd : 0 < d)
    (hs : ∀ A : Faces V d, moment μ d d A ∈
      Submodule.span F (moment μ d d '' {B | B.val.card < d}))
    (edge : V → V → Prop) (hv : ∀ v, μ {v} ≠ 0)
    (he : ∀ A : Finset V, ∀ v ∈ A, ∀ w ∈ A, edge v w → μ A = 0) :
    ∃ c : V → Fin (moment μ d (2*d)).rank, ∀ v w, edge v w → c v ≠ c w := by
  obtain ⟨X, hg, hx⟩ := multiplication hs
  have hprod (v w : V) (A B : Short V d) :
      ((X v * X w) (gen μ A)).val B.val = μ (insert w (insert v (A.val.val ∪ B.val.val))) := by
    rw [mul_apply_eq_comp, hx, hg]
    change μ (insert w A.val.val ∪ insert v B.val.val) = _
    rw [Finset.insert_union, Finset.union_insert]
  have hn (v : V) : X v ≠ 0 := by
    let E : Short V d := ⟨⟨∅, by simp⟩, hd⟩
    intro hz
    have h : (X v (gen μ E)).val E.val = μ {v} := by
      rw [hg]
      change μ (insert v ∅ ∪ ∅) = μ {v}
      simp
    rw [hz, LinearMap.zero_apply] at h
    exact hv v h.symm
  have hi (v : V) : X v * X v = X v := by
    apply operator_ext hs
    intro A B
    rw [hprod, Finset.insert_idem, hg]
    change _ = μ (insert v A.val.val ∪ B.val.val)
    rw [Finset.insert_union]
  have hc (v w : V) : X v * X w = X w * X v := by
    apply operator_ext hs
    intro A B
    rw [hprod, hprod, Finset.insert_comm]
  have hzero (v w : V) (h : edge v w) : X v * X w = 0 := by
    apply operator_ext hs
    intro A B
    rw [hprod, LinearMap.zero_apply]
    exact he _ v (by simp) w (by simp) h
  obtain ⟨c, hcol⟩ := color_of_projectors edge X hn hi hc hzero
  refine ⟨Fin.castLE (row_dimension μ d) ∘ c, fun v w hedge heq => ?_⟩
  exact hcol v w hedge (Fin.castLE_injective _ heq)

end Cslib.Communication.Hierarchy
