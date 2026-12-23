import PCProof.Basic

/-! # Signed weights for a threshold block -/
namespace PCAll.Block
open Finset
noncomputable section

def bit (b : ℕ) (x : Fin (3*b) → Bool) : Bool :=
  decide (b ≤ (Finset.univ.filter fun j => x j = true).card)

variable {b : ℕ} (K : Type) [Field K]

/-- A signed cube anchored at a. Positions in F can be flipped, each flip
changing the sign. Every other position is fixed. -/
private def coeff (F : Finset (Fin (3*b))) (a : Fin (3*b) → Bool)
    (i : Fin (3*b)) (v : Bool) : K :=
  if v = a i then 1 else if i ∈ F then -1 else 0

private def alt (F : Finset (Fin (3*b))) (a v : Fin (3*b) → Bool) : K :=
  ∏ i, coeff K F a i (v i)

/-- Direct factorization avoids division by two in characteristic two. -/
private theorem cancel (F : Finset (Fin (3*b))) (a : Fin (3*b) → Bool)
    (T : Finset (Fin (3*b))) (y : Fin (3*b) → Bool) (ht : T.card < F.card) :
    (∑ v, alt K F a v * PCL.cube K T y v) = 0 := by
  obtain ⟨i,hi,hit⟩ := not_subset.mp (show ¬ F ⊆ T from fun h => ht.not_ge (card_le_card h))
  let f (j : Fin (3*b)) (u : Bool) := if j ∈ T → u = y j then coeff K F a j u else 0
  have he (v : Fin (3*b) → Bool) : alt K F a v * PCL.cube K T y v = ∏ j, f j (v j) := by
    unfold f
    rw [Fintype.prod_ite_zero]
    by_cases h : ∀ j ∈ T, v j = y j <;> simp [PCL.cube,h,alt]
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  apply prod_eq_zero (mem_univ i)
  cases ha : a i <;> simp [f,hit,coeff,ha,hi]

/-- Restrict to the desired fiber and reverse the signs on the fiber
opposite the anchor. -/
private def signed (F : Finset (Fin (3*b))) (a : Fin (3*b) → Bool)
    (z : Bool) (v : Fin (3*b) → Bool) : K :=
  if bit b v = z then (if bit b a = z then alt K F a v else -alt K F a v) else 0

private theorem balanced (F : Finset (Fin (3*b))) (a : Fin (3*b) → Bool)
    (T : Finset (Fin (3*b))) (y : Fin (3*b) → Bool) (ht : T.card < F.card) :
    (∑ v, signed K F a true v * PCL.cube K T y v) =
      ∑ v, signed K F a false v * PCL.cube K T y v := by
  have h : (∑ v, signed K F a (bit b a) v * PCL.cube K T y v) =
      ∑ v, signed K F a (!bit b a) v * PCL.cube K T y v := by
    rw [←sub_eq_zero, ←sum_sub_distrib, ←cancel K F a T y ht]
    apply sum_congr rfl
    intro v _
    cases ha : bit b a <;> cases hv : bit b v <;> simp [signed, ha, hv]
  cases ha : bit b a
  · rw [ha] at h
    exact h.symm
  · rw [ha] at h
    exact h

variable {K} {F : Finset (Fin (3*b))} {a v : Fin (3*b) → Bool} {z : Bool}

private theorem support (h : signed K F a z v ≠ 0) :
    bit b v = z ∧ ∀ i, i ∉ F → v i = a i := by
  constructor
  · by_contra hn
    exact h (by simp [signed,hn])
  · intro i hi
    by_contra hia
    have hn : alt K F a v = 0 :=
      prod_eq_zero (mem_univ i) (by simp [coeff,hia,hi])
    exact h (by simp [signed,hn])

private theorem anchor (K : Type) [Field K] (F : Finset (Fin (3*b)))
    (a : Fin (3*b) → Bool) (z : Bool) :
    signed K F a z a = if z = bit b a then 1 else 0 := by
  by_cases h : bit b a = z
  · simp [signed,alt,coeff,h]
  · simp [signed,h,Ne.symm h]


/-- A narrow target can be extended to a face on which the threshold is
OR. Its unique false input is the face's all-zero free assignment. -/
private theorem small_face (hb : 0 < b) (S : Finset (Fin (3*b))) (x : Fin (3*b) → Bool)
    (hs : S.card < b) :
    ∃ (F : Finset (Fin (3*b))) (a : Fin (3*b) → Bool), F.card = b ∧
      (∀ i ∈ S, a i = x i) ∧ bit b a = false ∧
      ∀ v, bit b v = false → (∀ i, i ∉ F → v i = a i) → v = a := by
  have hroom : b ≤ Sᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨F,hF,hcard⟩ := exists_subset_card_eq hroom
  let D := S.filter fun i => x i = true
  have hd : D.card ≤ b-1 := by
    have h : D.card ≤ S.card := card_filter_le _ _
    omega
  have hbig : b-1 ≤ (D ∪ (S ∪ F)ᶜ).card := by
    refine le_trans ?_ (card_le_card (subset_union_right (s₁ := D)))
    rw [card_compl,Fintype.card_fin]
    have := card_union_le S F
    omega
  obtain ⟨A,hDA,hA,hc⟩ := exists_subsuperset_card_eq subset_union_left hd hbig
  let a (i : Fin (3*b)) := decide (i ∈ A)
  have ha (i) : a i = true ↔ i ∈ A := decide_eq_true_iff
  refine ⟨F,a,hcard,?_,?_,?_⟩
  · intro i hi
    apply Bool.eq_iff_iff.mpr
    rw [ha]
    constructor
    · intro h
      rcases mem_union.mp (hA h) with hm|hm
      · exact (mem_filter.mp hm).2
      · exact (mem_compl.mp hm (mem_union_left _ hi)).elim
    · exact fun h => hDA (mem_filter.mpr ⟨hi,h⟩)
  · have he : (univ.filter fun i => a i = true) = A := by ext; simp [ha]
    rw [bit,he,hc]
    exact decide_eq_false (by omega)
  · intro v hv hv'
    let B := univ.filter fun i => v i = true
    have hB : B.card < b := lt_of_not_ge (of_decide_eq_false hv)
    have hsub : A ⊆ B := by
      intro i hi
      have hn : i ∉ F := by
        intro h
        rcases mem_union.mp (hA hi) with hm|hm
        · exact mem_compl.mp (hF h) (mem_filter.mp hm).1
        · exact mem_compl.mp hm (mem_union_right _ h)
      exact mem_filter.mpr ⟨mem_univ _,(hv' i hn).trans ((ha i).mpr hi)⟩
    have he := eq_of_subset_of_card_le hsub (by omega)
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [ha, he]
    simp [B]

/-- Each signed fiber agrees on narrow faces. The specified target is
recovered as a literal when wide, and as the constant one when narrow. -/
theorem weights {b : ℕ} (hb : 0 < b) (K : Type) [Field K]
    (S : Finset (Fin (3*b))) (x : Fin (3*b) → Bool) :
    ∃ w : Bool → (Fin (3*b) → Bool) → K,
      (∀ z y, w z y ≠ 0 → bit b y = z) ∧
      (∀ (T : Finset (Fin (3*b))) (y : Fin (3*b) → Bool), T.card < b →
        (∑ v, w true v * PCL.cube K T y v) = ∑ v, w false v * PCL.cube K T y v) ∧
      (∀ z, (∑ v, w z v * PCL.cube K S x v) =
        if b ≤ S.card then (if z = bit b x then 1 else 0) else 1) := by
  by_cases hs : b ≤ S.card
  · obtain ⟨F,hF,hc⟩ := exists_subset_card_eq hs
    refine ⟨signed K F x, fun _ _ h => (support h).1, ?_, ?_⟩
    · intro T y ht
      exact balanced K F x T y (ht.trans_eq hc.symm)
    · intro z
      rw [if_pos hs,sum_eq_single x]
      · simp [anchor,PCL.cube]
      · intro v _ hne
        by_cases hz : signed K F x z v = 0
        · simp [hz]
        have h : ¬∀ i ∈ S, v i = x i := fun hh => hne (funext fun i =>
          if hi : i ∈ F then hh i (hF hi) else (support hz).2 i hi)
        simp [PCL.cube,h]
      · simp
  · obtain ⟨F,a,hc,hax,ha,hu⟩ := small_face hb S x (lt_of_not_ge hs)
    refine ⟨signed K F a,fun _ _ h => (support h).1,?_,?_⟩
    · intro T y ht
      exact balanced K F a T y (ht.trans_eq hc.symm)
    · intro z
      rw [if_neg hs]
      have hfalse : (∑ v, signed K F a false v * PCL.cube K S x v) = 1 := by
        rw [sum_eq_single a]
        · rw [anchor,ha,PCL.cube,if_pos hax]; simp
        · intro v _ hne
          have hz : signed K F a false v = 0 := by
            by_contra hn
            exact hne (hu v (support hn).1 (support hn).2)
          rw [hz,zero_mul]
        · simp
      cases z
      · exact hfalse
      · exact (balanced K F a S x ((lt_of_not_ge hs).trans_eq hc.symm)).trans hfalse

end
end PCAll.Block
