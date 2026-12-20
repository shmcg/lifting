import RR.Star

/-!
# A small cover for maximum stars

For each star minimize the passing row in the interval from the known ones
to a feasible upper bound. Intersect its columns with that row. This makes
the row a least nonzero position among all rows containing the known ones.
The resulting vectors give a triangular family in a fixed product space.
-/

namespace RR

open Finset

variable {𝔽 : Type} [Field 𝔽] {ι : Type} [DecidableEq ι] {f : Finset ι → Bool} {K t : ℕ}
  {Y U D T : Finset ι} {Ω : Finset (Finset ι)} {c : Bool}

private def Passes (f : Finset ι → Bool) (c : Bool) (U : Finset ι)
    (A : Fin t → Finset ι) (D : Finset ι) : Prop :=
  f (D ∩ U) = c ∧ ∀ i, f (D ∩ (U ∪ A i)) = !c

/-- If a row passes all tests of a maximum star then every intermediate base
has the correct color. A bad intermediate base would give one more change. -/
private theorem serves_of_passes (ht : TopSize f Y Ω c t) (hYU : Y ⊆ U)
    (hUT : U ⊆ T) (hT : T ∈ Ω) (hYD : Y ⊆ D) (hDT : D ⊆ T)
    {A : Fin t → Finset ι} (ha : ∀ i, Change f U (A i) ∧ A i ⊆ T)
    (hp : Pairwise fun i j => Disjoint (A i) (A j)) (hd : Passes f c U A D) :
    Serves f c U T D := by
  refine ⟨hDT, ?_⟩
  intro V hDV hVU
  by_contra hbad
  let E := V \ (D ∩ U)
  let B : Fin (t+1) → Finset ι := Fin.cons E (fun i => D ∩ A i)
  have hE : Change f (D ∩ U) E := by
    constructor
    · exact Finset.disjoint_left.mpr fun _ hj he => (mem_sdiff.mp he).2 hj
    · rw [show (D ∩ U) ∪ E = V from union_sdiff_of_subset hDV, hd.1]
      exact hbad
  have hEU : E ⊆ U := sdiff_subset.trans hVU
  have hdis (i : Fin t) : Disjoint E (D ∩ A i) :=
    Finset.disjoint_of_subset_left hEU
      (Finset.disjoint_of_subset_right inter_subset_right (ha i).1.1)
  have hi (i : Fin t) : Change f (D ∩ U) (D ∩ A i) := by
    constructor
    · exact Finset.disjoint_of_subset_left inter_subset_right
        (Finset.disjoint_of_subset_right inter_subset_right (ha i).1.1)
    · rw [← Finset.inter_union_distrib_left, hd.2, hd.1]
      exact Bool.not_ne_self c
  apply (Nat.not_succ_le_self t)
  apply ht.2
  refine ⟨D ∩ U, T, subset_inter hYD hYU, hT, inter_subset_right.trans hUT,
    hd.1, B, ?_, ?_⟩
  · rw [Fin.forall_fin_succ]
    simp only [B, Fin.cons_zero, Fin.cons_succ]
    exact ⟨⟨hE, hEU.trans hUT⟩, fun i => ⟨hi i, inter_subset_right.trans (ha i).2⟩⟩
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · exact hdis _
    · exact (hdis _).symm
    · exact Finset.disjoint_of_subset_left inter_subset_right
        (Finset.disjoint_of_subset_right inter_subset_right
          (hp (fun h => hij (congrArg Fin.succ h))))

variable [Fintype ι]

private def Marked (w : Witness 𝔽 f K) (Y : Finset ι) (t : ℕ) (D : Finset ι) : Prop :=
  Y ⊆ D ∧ ∃ v ∈ columnSpace w (t+1), v D ≠ 0 ∧ ∀ X, Y ⊆ X → v X ≠ 0 → D ⊆ X

private theorem marked_card (w : Witness 𝔽 f K) (C : Finset (Finset ι))
    (hm : ∀ D ∈ C, Marked w Y t D) : C.card ≤ 2^((K+2)*(t+1)) := by
  classical
  have hv (D : ↥C) := (hm _ D.property).2
  choose v hmem hnz hsub using hv
  apply le_trans _ (columnSpace_dim w (t+1))
  rw [← Fintype.card_coe]
  apply triangular_card _ (fun i : ↥C => i.val.card) Subtype.val v hmem hnz
  intro i j hne hle
  by_contra h
  have hji := hsub j _ (hm _ i.property).1 h
  exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hji hle).symm)

/-- Intersect every column index with D. On a row X the resulting product
tests precisely whether X ∩ D passes the original tests. -/
private theorem restricted_product (w : Witness 𝔽 f K) (c : Bool) (U D : Finset ι)
    (A : Fin t → Finset ι) :
    ∃ v ∈ columnSpace w (t+1), ∀ X, v X ≠ 0 ↔ Passes f c U A (X ∩ D) := by
  refine ⟨_, columnSpace_mem w c (D ∩ U) (fun i => D ∩ A i) le_rfl, ?_⟩
  intro X
  simp only [Pi.mul_apply, Finset.prod_apply, Matrix.col_apply, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const, w.spec,
    ← Finset.inter_union_distrib_left, ← Finset.inter_assoc, Passes]

private theorem exists_label (w : Witness 𝔽 f K) (ht : TopSize f Y Ω c t)
    (hYU : Y ⊆ U) (hT : T ∈ Ω) (hs : Star f c t U T) :
    ∃ D, Marked w Y t D ∧ Serves f c U T D := by
  classical
  obtain ⟨hUT, hu, A, ha, hp⟩ := hs
  have hpass : Passes f c U A T := by
    constructor
    · rwa [Finset.inter_eq_right.mpr hUT]
    · intro i
      rw [Finset.inter_eq_right.mpr (union_subset hUT (ha i).2), ← hu]
      exact Bool.eq_not_of_ne (ha i).1.2
  let S := univ.filter fun X => Y ⊆ X ∧ X ⊆ T ∧ Passes f c U A X
  have hne : S.Nonempty := ⟨T, mem_filter.mpr
    ⟨mem_univ _, hYU.trans hUT, Subset.rfl, hpass⟩⟩
  obtain ⟨D, hD, hmin⟩ := exists_min_image S Finset.card hne
  obtain ⟨hYD, hDT, hd⟩ := (mem_filter.mp hD).2
  refine ⟨D, ?_, serves_of_passes ht hYU hUT hT hYD hDT ha hp hd⟩
  obtain ⟨v, hv, hvx⟩ := restricted_product w c U D A
  refine ⟨hYD, v, hv, ?_, ?_⟩
  · rwa [hvx, Finset.inter_self]
  · intro X hYX hx
    have hXD : X ∩ D ∈ S := mem_filter.mpr ⟨mem_univ _, subset_inter hYX hYD,
      inter_subset_right.trans hDT, (hvx X).mp hx⟩
    have he := Finset.eq_of_subset_of_card_le inter_subset_right (hmin _ hXD)
    exact Finset.inter_eq_right.mp he

/-- Every maximum star can be served by one of a bounded number of labels. -/
theorem small_cover (w : Witness 𝔽 f K) (ht : TopSize f Y Ω c t) :
    ∃ C, Covers f Y Ω c t C ∧ C.card ≤ 2^((K+2)*(t+1)) := by
  classical
  let C := univ.filter (Marked w Y t)
  refine ⟨C, ?_, marked_card w C (Y := Y) (fun _ h => (mem_filter.mp h).2)⟩
  intro U T hYU hT hs
  obtain ⟨D, hm, hd⟩ := exists_label w ht hYU hT hs
  exact ⟨D, mem_filter.mpr ⟨mem_univ _, hm⟩, hd⟩

end RR
