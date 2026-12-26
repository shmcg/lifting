import PCProof.PCFace
import PCProof.PCSections

/-! # Transporting a projected identity to logical variables

The coefficient argument takes place on cells of the first mask. The
syntactic PC derivation takes place on rows. A substitution can identify
variables in the fresh literals of a refinement. A conflict then makes the
indicator zero. Compatible literals yield a refinement of no greater width.
-/

namespace PCAll
open Finset
open scoped Classical
noncomputable section

variable {V I Q K : Type} [DecidableEq I] [Field K] {D : ℕ}

def substRows (K : Type) [Field K] (σ : V → I) :
    ((V → Bool) → K) →ₗ[K] ((I → Bool) → K) where
  toFun f := fun z => f (z ∘ σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem substRows_span (σ : V → I) {A : Set (Term V)} {B : Set (Term I)}
    (mapTerms : ∀ p ∈ A, ∃ q ∈ B, q.1 ⊆ p.1.image σ ∧
      ∀ z, Fits p (z ∘ σ) → Fits q z)
    {f : (V → Bool) → K} (hf : f ∈ spanTerms K D A) :
    substRows K σ f ∈ spanTerms K D B := by
  suffices spanTerms K D A ≤ (spanTerms K D B).comap (substRows K σ) from this hf
  apply Submodule.span_le.mpr
  rintro _ ⟨p,hp,a,ha,hsize,rfl⟩
  obtain ⟨q,hq,hsub,hfits⟩ := mapTerms p hp
  change substRows K σ (ind K a) ∈ spanTerms K D B
  by_cases h : ∃ z, Fits a (z ∘ σ)
  · obtain ⟨z,hz⟩ := h
    have hpz : Fits p (z ∘ σ) :=
      fun i hi => (hz i (ha.1 hi)).trans (ha.2 i hi)
    apply Submodule.subset_span
    refine ⟨q,hq,(a.1.image σ,z),⟨hsub.trans (image_mono σ ha.1),hfits z hpz⟩,
      card_image_le.trans hsize,?_⟩
    funext w
    have e : Fits a (w ∘ σ) ↔ ∀ i ∈ a.1.image σ, w i = z i := by
      constructor
      · rintro hw j hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        exact (hw i hi).trans (hz i hi).symm
      · exact fun hw i hi => (hw _ (mem_image_of_mem σ hi)).trans (hz i hi)
    change ind K a (w ∘ σ) = _
    unfold Fits at e
    simp only [ind,PCL.cube,e]
  · have e : substRows K σ (ind K a) = 0 := by
      funext z
      change ind K a (z ∘ σ) = 0
      exact if_neg (show ¬ Fits a (z ∘ σ) from fun hz => h ⟨z,hz⟩)
    rw [e]
    exact Submodule.zero_mem _

variable [Fintype I] [DecidableEq Q]

/-- The term on the first mask after forgetting all unread cells. -/
def maskTerm (P : Finset (I × Q)) (owns : I → Prop) (a : I → Q)
    (p : Term (I × Q)) : Term P :=
  (univ.filter fun j : P => owns j.val.1 ∧ j.val.2 = a j.val.1 ∧ j.val ∈ p.1,
   fun j => p.2 j.val)

theorem maskTerm_spec (P : Finset (I × Q)) (owns : I → Prop) (a : I → Q)
    (p : Term (I × Q)) (hp : p.1 ⊆ P) :
    (project owns a p).1 ⊆ (maskTerm P owns a p).1.image (fun j : P => j.val.1) ∧
      ∀ z, Fits (maskTerm P owns a p) (fun j => z j.val.1) ↔ Fits (project owns a p) z := by
  have mk (i) (hi : i ∈ (project owns a p).1) :
      ∃ j ∈ (maskTerm P owns a p).1, j.val = (i,a i) := by
    obtain ⟨ho,ha⟩ := (mem_filter.mp hi).2
    exact ⟨⟨(i,a i),hp ha⟩,mem_filter.mpr ⟨mem_univ _,ho,rfl,ha⟩,rfl⟩
  constructor
  · intro i hi
    obtain ⟨j,hj,he⟩ := mk i hi
    exact mem_image.mpr ⟨j,hj,congrArg Prod.fst he⟩
  intro z
  constructor
  · intro h i hi
    obtain ⟨j,hj,he⟩ := mk i hi
    have hh : z j.val.1 = p.2 j.val := h j hj
    rw [he] at hh
    exact hh
  · intro h j hj
    obtain ⟨ho,he,hm⟩ := (mem_filter.mp hj).2
    have e : (j.val.1,a j.val.1) = j.val := Prod.ext rfl he.symm
    have h' : (j.val.1,a j.val.1) ∈ p.1 := e.symm ▸ hm
    have eq : z j.val.1 = p.2 (j.val.1,a j.val.1) :=
      h j.val.1 (mem_filter.mpr ⟨mem_univ _,ho,h'⟩)
    rw [e] at eq
    exact eq

def restrictTerm (P : Finset (I × Q)) (p : Term (I × Q)) : Term P :=
  (univ.filter fun j : P => j.val ∈ p.1,fun j => p.2 j.val)

def readSet (P : Finset (I × Q)) (owns : I → Prop) (a : I → Q) : Finset P :=
  univ.filter fun j : P => owns j.val.1 ∧ j.val.2 = a j.val.1

omit [Fintype I] in
theorem cut_restrict (P : Finset (I × Q)) (owns : I → Prop) (a : I → Q)
    (p : Term (I × Q)) :
    cut (readSet P owns a) (restrictTerm P p) = maskTerm P owns a p := by
  refine Prod.ext ?_ rfl
  ext j
  simp only [cut,readSet,restrictTerm,maskTerm,mem_inter,mem_filter,mem_univ,true_and]
  tauto

theorem logical_span {P : Finset (I × Q)} (owns : I → Prop) (a : I → Q)
    {p : Term (I × Q)} {A : Set (Term (I × Q))} (hp : p.1 ⊆ P)
    (hA : ∀ q ∈ A, q.1 ⊆ P)
    (h : ind K (cut (readSet P owns a) (restrictTerm P p)) ∈
      spanTerms K D (cut (readSet P owns a) '' (restrictTerm P '' A))) :
    ind K (project owns a p) ∈ spanTerms K D (project owns a '' A) := by
  let σ := fun j : P => j.val.1
  have e : ind K (project owns a p) =
      substRows K σ (ind K (cut (readSet P owns a) (restrictTerm P p))) := by
    rw [cut_restrict]
    funext z
    have he := (maskTerm_spec P owns a p hp).2 z
    unfold Fits at he
    change _ = ind K (maskTerm P owns a p) (fun j => z j.val.1)
    simp only [ind,PCL.cube,he]
    split_ifs <;> simp_all
  rw [e]
  apply substRows_span σ _ h
  rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
  rw [cut_restrict]
  have hm := maskTerm_spec P owns a q (hA q hq)
  exact ⟨_,⟨q,hq,rfl⟩,hm.1,fun z => (hm.2 z).mp⟩

end
end PCAll
