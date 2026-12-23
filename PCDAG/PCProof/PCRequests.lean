import PCProof.PCExceptions
import PCProof.PCPullback
import PCProof.PCBudget

/-!
# Physical covers for a fixed request

The parent and child families are chosen after the first mask and before
the owner and read addresses are known. The root uses the empty term.
Inapplicable requests use empty families. A single-child request repeats
its chosen child in the two-child argument.
-/

namespace PCAll.Pruning
open Finset
open scoped Classical
noncomputable section

variable {I Q : Type} [Fintype I] [Fintype Q] [DecidableEq I] [DecidableEq Q] {s r : ℕ}

/-- A request is decided by a single physical span event. All uncovered
points are charged to the same mask-word exceptional set. -/
theorem request_terms (K : Type) [Field K] (D : ℕ)
    (B : Fin s → Set (Table I Q)) (C : Cuts I Q r) (P : Finset (I × Q))
    (root : Fin s) (u w : Fin s → Fin s)
    (full : B root = Set.univ) (earlier : ∀ v, u v < v → w v < v) (j : Request s) :
    ∃ L M : Set (Term (I × Q)),
      (∀ p ∈ L, p.1.card ≤ r ∧ p.1 ⊆ P) ∧
      (∀ p ∈ M, p.1.card ≤ r ∧ p.1 ⊆ P) ∧
      (∀ y, (∃ p ∈ L, Fits p y) → (¬∃ p ∈ M, Fits p y) → (P,y) ∈ exceptions B C) ∧
      ∀ (owns : I → Prop) (a : I → Q),
        (∀ p ∈ restrictTerm P '' L, ind K (cut (readSet P owns a) p) ∈
          spanTerms K D (cut (readSet P owns a) '' (restrictTerm P '' M))) →
        check K D (lists B C P) root u w owns a j := by
  let T := (lists B C P).physical
  have narrow (v : Fin s) : ∀ p ∈ T v, p.1.card ≤ r ∧ p.1 ⊆ P :=
    fun _ h => ⟨h.1,h.2.1⟩
  let strips := fun (owns : I → Prop) (a : I → Q) (v : Fin s) =>
    project owns a '' T v
  let target := fun (owns : I → Prop) (a : I → Q) =>
    check K D (lists B C P) root u w owns a j
  suffices h : ∃ L M : Set (Term (I × Q)),
      (∀ p ∈ L, p.1.card ≤ r ∧ p.1 ⊆ P) ∧
      (∀ p ∈ M, p.1.card ≤ r ∧ p.1 ⊆ P) ∧
      (∀ y, (P,y) ∉ exceptions B C → (∃ p ∈ L, Fits p y) → ∃ p ∈ M, Fits p y) ∧
      ∀ (owns : I → Prop) (a : I → Q),
        (∀ p ∈ project owns a '' L, ind K p ∈ spanTerms K D (project owns a '' M)) →
        target owns a by
    obtain ⟨L,M,hL,hM,hcov,hlog⟩ := h
    refine ⟨L,M,hL,hM,?_,?_⟩
    · intro y hy miss
      by_contra ok
      exact miss (hcov y ok hy)
    · intro owns a good
      apply hlog owns a
      rintro _ ⟨p,hp,rfl⟩
      exact logical_span owns a (hL p hp).2 (fun q hq => (hM q hq).2)
        (good _ ⟨p,hp,rfl⟩)
  by_cases done : ∀ owns a, target owns a
  · exact ⟨∅, ∅, by simp, by simp, by simp, fun owns a _ => done owns a⟩
  cases j with
  | none =>
    let e : Term (I × Q) := (∅,fun _ => false)
    refine ⟨{e},T root,?_,narrow root,?_,?_⟩
    · simp [e]
    · exact fun y ok _ => (valid_off_exceptions B C ok).1 root full
    · intro owns a h
      have he : ind K (project owns a e) = 1 := by
        funext z
        simp [ind,project,PCL.cube,e]
      have h' := h _ ⟨e,rfl,rfl⟩
      rw [he] at h'
      exact h'
  | some j =>
    obtain ⟨v,k⟩ := j
    have hu : u v < v := by
      by_contra hn
      exact done (fun owns a => by simp [target,check,hn])
    have hw := earlier v hu
    suffices hpair : ∃ i l : Fin s, i < v ∧ l < v ∧ B v ⊆ B i ∪ B l ∧
        ∀ (owns : I → Prop) (a : I → Q),
          (∀ p ∈ strips owns a v, ind K p ∈ spanTerms K D
            (strips owns a i ∪ strips owns a l)) → target owns a by
      obtain ⟨i,l,hi,hl,hcov,hreq⟩ := hpair
      refine ⟨T v,T i ∪ T l,narrow v,?_,?_,?_⟩
      · intro p hp
        exact hp.elim (narrow i p) (narrow l p)
      · intro y ok hy
        have hsub (t : Fin s) (ht : t ∈ ({i,l} : Finset (Fin s))) : t < v := by
          simp only [mem_insert,mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact hi
          · exact hl
        have hcover : ∀ x ∈ B v, ∃ t ∈ ({i,l} : Finset (Fin s)), x ∈ B t := by
          intro x hx
          rcases hcov hx with h | h
          · exact ⟨i,by simp,h⟩
          · exact ⟨l,by simp,h⟩
        obtain ⟨t,ht,p,hp,hfit⟩ :=
          (valid_off_exceptions B C ok).2 v {i,l} hsub hcover hy
        refine ⟨p,?_,hfit⟩
        simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact .inl hp
        · exact .inr hp
      · intro owns a h
        rw [Set.image_union] at h
        exact hreq owns a h
    by_cases h₀ : k = 0
    · have h : B v ⊆ B (u v) := by
        by_contra hn
        exact done (fun owns a => by simp [target,check,h₀,hn])
      refine ⟨u v,u v,hu,hu,by simpa using h,?_⟩
      intro owns a hs
      rw [Set.union_self] at hs
      simpa [target,check,h₀,hu,h] using hs
    by_cases h₁ : k = 1
    · have h : B v ⊆ B (w v) := by
        by_contra hn
        exact done (fun owns a => by simp [target,check,h₁,hn])
      refine ⟨w v,w v,hw,hw,by simpa using h,?_⟩
      intro owns a hs
      rw [Set.union_self] at hs
      simpa [target,check,h₀,h₁,hu,h] using hs
    have h : B v ⊆ B (u v) ∪ B (w v) := by
      by_contra hn
      exact done (fun owns a => by simp [target,check,h₀,h₁,hn])
    refine ⟨u v,w v,hu,hw,h,?_⟩
    intro owns a hs
    simpa [target,check,h₀,h₁,hu,h] using hs

end
end PCAll.Pruning
