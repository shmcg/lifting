import PCProof.PCWitnesses

/-!
# Lifting a bad projected span to a generator on physical cells

The functional acts on logical evaluations on the full cell set, using
only the read coordinates. Multiplying by the alternating sign on those
coordinates yields vanishing differences on physical child faces.
-/
namespace PCAll
open Finset
open scoped Classical
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {X : Finset I} {D r : ℕ} {A : Set (Term I)}

def cut (X : Finset I) (a : Term I) : Term I := (a.1 ∩ X,a.2)

private def signOn (K : Type) [Field K] (X : Finset I) (z : I → Bool) : K :=
  ∏ i ∈ X, if z i = false then (-1:K) else 1

omit [Fintype I] [DecidableEq I] in
private theorem signSq (X : Finset I) (z : I → Bool) :
    signOn K X z * signOn K X z = 1 := by
  rw [signOn,← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  split <;> simp

private def pull (X : Finset I) (ℓ : ((I → Bool) → K) →ₗ[K] K) (z : I → Bool) :=
  signOn K X z * ℓ (ind K (X,z))

private theorem pull_dep (X : Finset I) (ℓ : ((I → Bool) → K) →ₗ[K] K) :
    Depends X (pull X ℓ) := by
  intro z w he
  have hs : signOn K X z = signOn K X w := by
    apply prod_congr rfl
    intro i hi
    rw [he i hi]
  have hu : ind K (X,z) = ind K (X,w) := by
    funext y
    have h : (∀ i ∈ X,y i = z i) ↔ (∀ i ∈ X,y i = w i) :=
      ⟨fun hy i hi => (hy i hi).trans (he i hi),fun hy i hi => (hy i hi).trans (he i hi).symm⟩
    simp only [ind,PCL.cube,h]
    split_ifs <;> simp_all
  rw [pull,pull,hs,hu]

private theorem sum_cut {p : Term I} (hp : Xᶜ ⊆ p.1) :
    (∑ z, if Fits p z then ind K (X,z) else 0) = ind K (cut X p) := by
  funext y
  let w : I → Bool := fun i => if i ∈ X then y i else p.2 i
  have hfit : Fits p w ↔ Fits (cut X p) y := by
    constructor
    · intro h i hi
      obtain ⟨hi,hx⟩ := mem_inter.mp hi
      simpa [w,hx] using h i hi
    · intro h i hi
      by_cases hx : i ∈ X
      · exact (if_pos hx).trans (h i (mem_inter.mpr ⟨hi,hx⟩))
      · exact if_neg hx
  rw [sum_apply,sum_eq_single w]
  · have h : Fits (X,w) y := fun i hi => (if_pos hi).symm
    by_cases hf : Fits p w
    · rw [if_pos hf]
      exact (if_pos h).trans (if_pos (hfit.mp hf)).symm
    · rw [if_neg hf]
      exact (if_neg (mt hfit.mpr hf)).symm
  · intro z _ hn
    by_cases hf : Fits p z
    · rw [if_pos hf]
      have hu : ¬ Fits (X,z) y := by
        intro hy
        apply hn
        funext i
        by_cases hi : i ∈ X
        · exact (hy i hi).symm.trans (if_pos hi).symm
        · exact (hf i (hp (mem_compl.mpr hi))).trans (if_neg hi).symm
      exact if_neg hu
    · rw [if_neg hf]; rfl
  · simp

private theorem pull_diff (ℓ : ((I → Bool) → K) →ₗ[K] K) {p : Term I} (hp : Xᶜ ⊆ p.1) :
    difference (pull X ℓ) p = signOn K Xᶜ p.2 * ℓ (ind K (cut X p)) := by
  rw [difference_eq,← sum_cut hp,map_sum,mul_sum]
  apply sum_congr (by ext; simp)
  intro z _
  by_cases h : Fits p z
  · have he : signOn K Xᶜ z = signOn K Xᶜ p.2 := by
      apply prod_congr rfl
      intro i hi
      rw [h i (hp hi)]
    have hs : parityWeight K z = signOn K X z * signOn K Xᶜ z := by
      rw [signOn,signOn,prod_mul_prod_compl]
      simp only [parityWeight,← prod_filter,prod_const]
    rw [if_pos h,if_pos h,hs,pull,he]
    calc
      _ = (signOn K X z * signOn K X z) * (signOn K Xᶜ p.2 * ℓ (ind K (X,z))) := by ring
      _ = _ := by rw [signSq,one_mul]
  · rw [if_neg h,if_neg h,map_zero,mul_zero]

private theorem pull_low {ℓ : ((I → Bool) → K) →ₗ[K] K}
    (he : spanTerms K D (cut X '' A) ≤ LinearMap.ker ℓ) :
    LocalZeros (Fintype.card I - X.card + D) A (pull X ℓ) := by
  intro a ha b hb hs
  by_cases hc : Xᶜ ⊆ b.1
  · rw [pull_diff ℓ hc]
    have hcut : Refines (cut X b) (cut X a) :=
      ⟨fun _ hi => mem_inter.mpr ⟨hb.1 (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩,
       fun _ hi => hb.2 _ (mem_inter.mp hi).1⟩
    have hsize : (cut X b).1.card ≤ D := by
      have heq : b.1 \ Xᶜ = b.1 ∩ X := by ext; simp
      have hcard := card_sdiff_of_subset hc
      rw [heq,card_compl] at hcard
      simp only [cut]
      omega
    have hz := LinearMap.mem_ker.mp (he (Submodule.subset_span
      (show ind K (cut X b) ∈ _ from ⟨cut X a,⟨a,ha,rfl⟩,cut X b,hcut,hsize,rfl⟩)))
    rw [hz,mul_zero]
  · obtain ⟨i,hi,hb'⟩ := not_subset.mp hc
    exact missing (pull_dep X ℓ) (mem_compl.mp hi) hb'

private theorem pull_top {ℓ : ((I → Bool) → K) →ₗ[K] K} {C : Term I}
    (hne : ℓ (ind K (cut X C)) ≠ 0) :
    difference (pull X ℓ * ind K C) (outer (X ∪ C.1)) ≠ 0 := by
  let U := X ∪ C.1
  let b : Term I := (C.1 ∪ Uᶜ, fun i => if i ∈ C.1 then C.2 i else false)
  have heq : ind K C * ind K (outer U) = ind K b := by
    funext z
    have fit : Fits b z ↔ Fits C z ∧ Fits (outer U) z := by
      constructor
      · intro h
        constructor
        · intro i hi
          exact (h i (mem_union_left _ hi)).trans (if_pos hi)
        · intro i hi
          have hc : i ∉ C.1 := fun h' => (mem_compl.mp hi) (mem_union_right _ h')
          exact (h i (mem_union_right _ hi)).trans (if_neg hc)
      · rintro ⟨ha,hb⟩ i hi
        by_cases hc : i ∈ C.1
        · exact (ha i hc).trans (if_pos hc).symm
        · exact (hb i ((mem_union.mp hi).resolve_left hc)).trans (if_neg hc).symm
    simp only [Pi.mul_apply,ind,PCL.cube]
    unfold Fits at fit
    simp only [fit]
    split_ifs <;> simp_all
  have hb : Xᶜ ⊆ b.1 := by
    intro i hi
    by_cases hc : i ∈ C.1
    · exact mem_union_left _ hc
    · exact mem_union_right _ (mem_compl.mpr (fun h =>
        (mem_compl.mp hi) ((mem_union.mp h).resolve_right hc)))
  have hcut : ind K (cut X b) = ind K (cut X C) := by
    funext z
    have fit : Fits (cut X b) z ↔ Fits (cut X C) z := by
      constructor
      · intro h i hi
        obtain ⟨hc,hx⟩ := mem_inter.mp hi
        exact (h i (mem_inter.mpr ⟨mem_union_left _ hc,hx⟩)).trans (if_pos hc)
      · intro h i hi
        obtain ⟨h₁,hx⟩ := mem_inter.mp hi
        have hc := (mem_union.mp h₁).resolve_right (fun h' =>
          (mem_compl.mp h') (mem_union_left _ hx))
        exact (h i (mem_inter.mpr ⟨hc,hx⟩)).trans (if_pos hc).symm
    unfold Fits at fit
    simp only [ind,PCL.cube,fit]
    split_ifs <;> simp_all
  change difference _ (outer U) ≠ 0
  rw [difference,test_mul,heq,← difference,pull_diff ℓ hb,hcut]
  apply mul_ne_zero _ hne
  intro hz
  have h := signSq (K := K) Xᶜ b.2
  rw [hz,zero_mul] at h
  exact zero_ne_one h

/-- One failing parent at X gives the generator with support X ∪ C. -/
theorem generator_of_failure {C : Term I} {H : Set (I → Bool)}
    (hr : C.1.card ≤ r) (hd : r ≤ D)
    (support : ∀ z, Fits C z → z ∉ H → ∃ a ∈ A, Fits a z)
    (fail : ind K (cut X C) ∉ spanTerms K D (cut X '' A)) :
    ∃ f : (I → Bool) → K, Generator A H D r (X ∪ C.1) f := by
  obtain ⟨ℓ,hne,he⟩ := Submodule.exists_le_ker_of_notMem fail
  refine ⟨pull X ℓ * ind K C, ?_, pull_top hne, ?_, ?_⟩
  · intro z w h
    rw [Pi.mul_apply,Pi.mul_apply,pull_dep X ℓ z w (fun i hi => h i (mem_union_left _ hi))]
    have hfit : Fits C z ↔ Fits C w :=
      ⟨fun hz i hi => (h i (mem_union_right _ hi)).symm.trans (hz i hi),
        fun hw i hi => (h i (mem_union_right _ hi)).trans (hw i hi)⟩
    unfold Fits at hfit
    simp only [ind,PCL.cube,hfit]
    split_ifs <;> simp_all
  · intro z hz
    apply support
    by_contra hn
    have h : ind K C z = 0 := if_neg hn
    exact hz (by simp [h])
  · intro a ha b hb hs
    rw [difference,test_mul]
    apply LinearMap.mem_ker.mp (localZeros_iff.mp (pull_low he) _)
    apply intersection_in_span ha hb
    have hle : X.card ≤ (X ∪ C.1).card := card_le_card subset_union_left
    omega

/-- Simultaneous span lemma with holes. The joint law of (X,J) has
the one-third marginal for J. The charge hypothesis is the conditional
inclusion estimate for up to r additional cells, without normalization.
No factor depending on the number of parents enters the conclusion. -/
theorem cover_with_holes (K : Type) [Field K] (parents children : Set (Term I))
    (p : Finset I → Finset I → ℝ)
    (hp : ∀ X S, 0 ≤ p X S)
    (law : ∀ S, ∑ X, p X S = layerWeight (Fintype.card I) S.card)
    (charge : ∀ X U : Finset I, U.card ≤ r →
      (∑ S, p X S) ≤ (8:ℝ)^r * ∑ S ∈ univ.filter (fun S => X ∪ U ⊆ S), p X S)
    (hd : 2*r ≤ D)
    (hC : ∀ C ∈ parents, C.1.card ≤ r) (hA : ∀ a ∈ children, a.1.card ≤ r) :
    let holes := {z | (∃ C ∈ parents, Fits C z) ∧ ¬ ∃ a ∈ children, Fits a z}
    let bad := univ.filter (fun X : Finset I =>
      ∃ C ∈ parents, ind K (cut X C) ∉ spanTerms K D (cut X '' children))
    (∑ X ∈ bad, ∑ S, p X S) ≤ (8:ℝ)^r *
      (2 * ((1/2 : ℝ)^(D - 2*r + 1) + holes.ncard / (2:ℝ)^(Fintype.card I))) := by
  intro holes bad
  apply bad_read_estimate (K := K) p bad hp law hd hA
  intro X hx
  obtain ⟨C,hc,fail⟩ := (mem_filter.mp hx).2
  refine ⟨X ∪ C.1,generator_of_failure (hC C hc) (by omega) ?_ fail,charge X C.1 (hC C hc)⟩
  intro z hz h
  by_contra ha
  exact h ⟨⟨C,hc,hz⟩,ha⟩

end
end PCAll
