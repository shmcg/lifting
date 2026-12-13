/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.MomentBasic

/-!
# Stabilization of the truncated moment space

When a degree $d$ row is independent of lower degrees, all of its $2^d$
divisors are independent against columns of degree at most $2d$.
-/

public section

namespace Cslib.Communication.Hierarchy

variable {V F : Type} [Fintype V] [DecidableEq V] [Field F]

/-- If a degree $d$ row is needed, the full matrix has rank at least $2^d$.
We shift any candidate dependence by the variables missing from a largest term. -/
theorem moment_span (μ : Finset V → F) (d : ℕ) (_hd : 0 < d)
    (h : (moment μ d (2*d)).rank < 2^d) (A : Faces V d) :
    moment μ d d A ∈ Submodule.span F (moment μ d d '' {B | B.val.card < d}) := by
  classical
  by_cases hA : A.val.card < d
  · exact Submodule.subset_span ⟨A, hA, rfl⟩
  have hcard : A.val.card = d := Nat.le_antisymm A.property (Nat.le_of_not_gt hA)
  let S := Submodule.span F (moment μ d d '' {B | B.val.card < d})
  change moment μ d d A ∈ S
  by_contra hfail
  let I := ↥(A.val.powerset)
  have hsub (J : I) : J.val ⊆ A.val := Finset.mem_powerset.mp J.property
  let idx (J : I) : Faces V d := ⟨J.val, (Finset.card_le_card (hsub J)).trans A.property⟩
  let M := moment μ d (2*d)
  have hi : LinearIndependent F (fun J : I => M (idx J)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra hci
    let U := Finset.univ.filter (fun J : I => c J ≠ 0)
    have hU : U.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩⟩
    obtain ⟨H, hH, hmax⟩ := Finset.exists_max_image U (fun J => J.val.card) hU
    have hnonzero : c H ≠ 0 := (Finset.mem_filter.mp hH).2
    let R := A.val \ H.val
    have hR : R ⊆ A.val := Finset.sdiff_subset
    let shift (J : I) : Faces V d := ⟨J.val ∪ R,
      (Finset.card_le_card (Finset.union_subset (hsub J) hR)).trans A.property⟩
    have htop : shift H = A := Subtype.ext (Finset.union_sdiff_of_subset (hsub H))
    -- Moving R from a column index to the row index preserves each entry.
    have hshift : ∑ J : I, c J • moment μ d d (shift J) = 0 := by
      funext B
      let col : Faces V (2*d) := ⟨R ∪ B.val, by
        have h1 := (Finset.card_le_card hR).trans A.property
        have h2 := B.property
        exact (Finset.card_union_le _ _).trans (by omega)⟩
      have hcol := congrFun hc col
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, M, moment, Matrix.of_apply,
        shift, col, idx, Finset.union_assoc] at hcol ⊢
      exact hcol
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ H), htop] at hshift
    apply hfail
    apply (S.smul_mem_iff hnonzero).mp
    rw [add_eq_zero_iff_eq_neg.mp hshift]
    apply S.neg_mem
    apply S.sum_mem
    intro J hJ
    by_cases hcJ : c J = 0
    · rw [hcJ, zero_smul]
      exact S.zero_mem
    -- Every other surviving term has smaller degree after the shift.
    apply S.smul_mem
    apply Submodule.subset_span
    refine ⟨shift J, ?_, rfl⟩
    have hlt : J.val ∪ R ⊂ A.val := by
      refine ⟨Finset.union_subset (hsub J) hR, ?_⟩
      intro hcov
      have hHJ : H.val ⊆ J.val := by
        intro x hx
        exact (Finset.mem_union.mp (hcov (hsub H hx))).resolve_right
          (Finset.notMem_sdiff_of_mem_right hx)
      have hle := hmax J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcJ⟩)
      exact (Finset.mem_erase.mp hJ).1 (Subtype.ext (Finset.eq_of_subset_of_card_le hHJ hle).symm)
    exact (Finset.card_lt_card hlt).trans_le A.property
  have hrows : Fintype.card I ≤ M.rank := by
    rw [← finrank_span_eq_card hi, ← Matrix.finrank_span_range_row]
    exact Submodule.finrank_mono (Submodule.span_mono (by
      rintro _ ⟨J, rfl⟩
      exact ⟨idx J, rfl⟩))
  rw [show Fintype.card I = 2^d by rw [Fintype.card_coe, Finset.card_powerset, hcard]] at hrows
  exact (Nat.not_le_of_gt h) hrows

end Cslib.Communication.Hierarchy
