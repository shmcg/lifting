import PCProof.PCPruning
import PCProof.PCErase

/-!
# One exceptional set for all requests

Use the same exceptional mask-word pairs for the root and for every
cover. Charging the two endpoints together keeps the total below
s / 10^(r+1), the allowance in the final union bound.
-/
namespace PCAll.Pruning
open Finset Erase
open scoped Classical
noncomputable section

variable {I Q V : Type} [Fintype V] [DecidableEq V] {s r : ℕ}

theorem left_marginal (L : Finset (V → Bool)) :
    ∑ z ∈ (univ : Finset (Finset V)) ×ˢ L, right z = ∑ x ∈ L, left x := by
  rw [sum_product]
  simp only [right, ← mul_sum, ← sum_mul, weight_total, one_mul]

variable [Fintype I] [Fintype Q] [DecidableEq I] [DecidableEq Q]

def cutsOf (F : ∀ B : Set (Table I Q), Cover B r) : Cuts I Q r where
  left B := (F B).L
  right B := (F B).M
  cover B := (F B).cert

abbrev Pair (I Q : Type) := Finset (I × Q) × Table I Q

def charged (C : Cuts I Q r) (A : Set (Table I Q)) : Finset (Pair I Q) :=
  (univ ×ˢ C.left A) ∪ C.right A

def exceptions (B : Fin s → Set (Table I Q)) (C : Cuts I Q r) : Finset (Pair I Q) :=
  univ.biUnion fun v => charged C (sectionAt B C v)

variable (B : Fin s → Set (Table I Q)) (C : Cuts I Q r)

theorem exception_mass (F : ∀ A : Set (Table I Q), Cover A r) :
    ∑ z ∈ exceptions B (cutsOf F), right z ≤ (s:ℝ) / 10^(r+1) := by
  let g (v : Fin s) := charged (cutsOf F) (sectionAt B (cutsOf F) v)
  have one (A : Set (Table I Q)) :
      ∑ z ∈ charged (cutsOf F) A, right z ≤ 1/10^(r+1) := by
    let L := (univ : Finset (Finset (I × Q))) ×ˢ (F A).L
    have h := sum_union_inter (s₁ := L) (s₂ := (F A).M) (f := right)
    have hn : 0 ≤ ∑ z ∈ L ∩ (F A).M, right z := sum_nonneg fun z _ => (right_pos z).le
    have h' := (F A).mass
    rw [← left_marginal] at h'
    exact (le_add_of_nonneg_right hn).trans (h.le.trans h')
  have hb : ∑ z ∈ univ.biUnion g, right z ≤ ∑ v, ∑ z ∈ g v, right z := by
    generalize (univ : Finset (Fin s)) = t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [biUnion_insert, sum_insert hi]
      exact (le_add_of_nonneg_right
        (sum_nonneg (s := g i ∩ t.biUnion g) fun z _ => (right_pos z).le)).trans
          (sum_union_inter.le.trans (add_le_add le_rfl ih))
  refine hb.trans ?_
  have h := sum_le_sum (s := (univ : Finset (Fin s))) fun v _ => one (sectionAt B (cutsOf F) v)
  simpa [g,mul_one_div] using h

theorem valid_off_exceptions {P : Finset (I × Q)} {y : Table I Q}
    (ok : (P,y) ∉ exceptions B C) :
    (∀ v, B v = Set.univ → Covered B C P v y) ∧
    (∀ v (T : Finset (Fin s)), (∀ u ∈ T, u < v) → (∀ x ∈ B v, ∃ u ∈ T, x ∈ B u) →
      Covered B C P v y → ∃ u ∈ T, Covered B C P u y) := by
  have out (v) : (P,y) ∉ charged C (sectionAt B C v) :=
    fun h => ok (mem_biUnion.mpr ⟨v,mem_univ _,h⟩)
  constructor
  · intro v full
    by_contra h
    rcases root_hole B C full h with ⟨u,hu⟩|hv
    · exact out u (mem_union_left _ (mem_product.mpr ⟨mem_univ _,hu⟩))
    · exact out v (mem_union_right _ hv)
  · intro v T earlier cov par
    by_contra! h
    obtain ⟨u,_,hu⟩ := child_hole B C T earlier cov par h
    exact out u (mem_union_right _ hu)

end
end PCAll.Pruning
