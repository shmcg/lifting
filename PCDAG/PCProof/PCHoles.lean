import PCProof.PCDual
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Sampling the small Hamming ball and the holes

A finite-difference version of the dimension argument in §6. Given
the global and local degree bounds as vanishing alternating sums, a
function supported on the parent union is determined by the specified
samples for *every* center. The bound has no factor counting parents.
-/

namespace PCAll
open Finset
open scoped Classical
noncomputable section

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
variable {L D r : ℕ}

def changed (c z : I → Bool) : Finset I := univ.filter (fun i => z i ≠ c i)

omit [DecidableEq I] in
theorem changed_size (c z : I → Bool) : (changed c z).card ≤ Fintype.card I :=
  card_le_univ _

/-- The sampling set. Negative small radius means the first class of
samples is empty. -/
def samples (c : I → Bool) (H : Set (I → Bool)) (L a : ℕ) :
    Finset (I → Bool) :=
  univ.filter (fun z => (changed c z).card + a ≤ L ∨
    ((changed c z).card ≤ L ∧ z ∈ H))

private theorem strictly_closer {c z y : I → Bool} (hne : y ≠ z)
    (h : ∀ i ∈ (changed c z)ᶜ, y i = z i) :
    (changed c y).card < (changed c z).card := by
  have hs : changed c y ⊆ changed c z := by
    intro i hi
    by_contra hz
    have hy := (mem_filter.mp hi).2
    exact hz (mem_filter.mpr ⟨mem_univ i,by rw [← h i (mem_compl.mpr hz)]; exact hy⟩)
  apply card_lt_card
  refine ⟨hs,fun rev => hne ?_⟩
  funext i
  by_cases hi : i ∈ changed c z
  · have hy := Bool.eq_not_of_ne (mem_filter.mp (rev hi)).2
    exact hy.trans (Bool.eq_not_of_ne (mem_filter.mp hi).2).symm
  · exact h i (mem_compl.mpr hi)

/-- A nearest nonzero point forces a nonzero alternating sum on each
face through it that fixes every position agreeing with the center. -/
theorem nearest {c z : I → Bool} {f : (I → Bool) → K}
    (hz : f z ≠ 0) (hmin : ∀ y, f y ≠ 0 → (changed c z).card ≤ (changed c y).card)
    (T : Finset I) (h : (changed c z)ᶜ ⊆ T) :
    difference f (T,z) ≠ 0 := by
  rw [difference_eq, sum_eq_single z]
  · rw [if_pos (show Fits (T,z) z from fun _ _ => rfl)]
    have hw : parityWeight K z ≠ 0 := by
      intro he
      have hh := parity_square (K := K) z
      rw [he,zero_mul] at hh
      exact zero_ne_one hh
    exact mul_ne_zero hw hz
  · intro y _ hne
    split
    next hy =>
      have hlt := strictly_closer hne (fun i hi => hy i (h hi))
      have hf : f y = 0 := by
        by_contra h'
        exact hlt.not_ge (hmin y h')
      rw [hf,mul_zero]
    next => rfl
  · simp

/-- The global degree bound handles points beyond the large ball. At a
point between the two radii we instead test a face in a containing child.
For a negative local degree the test can be a singleton. -/
theorem determined {c : I → Bool} {H : Set (I → Bool)} {A : Set (Term I)}
    {f : (I → Bool) → K}
    (hd : 2*r ≤ D) (width : ∀ p ∈ A, p.1.card ≤ r)
    (support : ∀ z, f z ≠ 0 → z ∉ H → ∃ p ∈ A, Fits p z)
    (high : ∀ p : Term I, p.1.card + L < Fintype.card I → difference f p = 0)
    (low : LocalZeros (Fintype.card I - L + D - r) A f)
    (seen : ∀ z ∈ samples c H L (D - 2*r + 1), f z = 0) :
    f = 0 := by
  by_contra hn
  have hnon : (univ.filter fun z => f z ≠ 0).Nonempty := by
    obtain ⟨z,hz⟩ := Function.ne_iff.mp hn
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  obtain ⟨z,hz,hz'⟩ := exists_min_image _ (fun z => (changed c z).card) hnon
  have hne := (mem_filter.mp hz).2
  have hmin : ∀ y, f y ≠ 0 → (changed c z).card ≤ (changed c y).card :=
    fun y hy => hz' y (mem_filter.mpr ⟨mem_univ _,hy⟩)
  have hncard := changed_size c z
  have hL : (changed c z).card ≤ L := by
    by_contra hfar
    apply nearest hne hmin _ (Subset.refl _)
    apply high
    simp only [card_compl]
    omega
  have notSeen : z ∉ samples c H L (D-2*r+1) := fun h => hne (seen z h)
  have hH : z ∉ H := fun he => notSeen (mem_filter.mpr ⟨mem_univ _,.inr ⟨hL,he⟩⟩)
  have hl : ¬ (changed c z).card + (D-2*r+1) ≤ L :=
    fun he => notSeen (mem_filter.mpr ⟨mem_univ _,.inl he⟩)
  obtain ⟨p,hp,hfit⟩ := support z hne hH
  apply nearest hne hmin (p.1 ∪ (changed c z)ᶜ) subset_union_right
  apply low p hp _ ⟨subset_union_left,hfit⟩
  apply (card_union_le _ _).trans
  rw [card_compl]
  have hs := width p hp
  omega

theorem sample_dimension (c : I → Bool) (H : Set (I → Bool)) (A : Set (Term I))
    (V : Submodule K ((I → Bool) → K))
    (hd : 2*r ≤ D) (width : ∀ p ∈ A, p.1.card ≤ r)
    (support : ∀ f ∈ V, ∀ z, f z ≠ 0 → z ∉ H → ∃ p ∈ A, Fits p z)
    (high : ∀ f ∈ V, ∀ p : Term I, p.1.card + L < Fintype.card I → difference f p = 0)
    (low : ∀ f ∈ V, LocalZeros (Fintype.card I - L + D - r) A f) :
    Module.finrank K V ≤ (samples c H L (D - 2*r + 1)).card := by
  let S := samples c H L (D - 2*r + 1)
  let ev : V →ₗ[K] (S → K) := {
    toFun := fun f z => f.val z
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have he : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    exact determined hd width (support _ f.property) (high _ f.property) (low _ f.property)
      (fun z hz => congrFun hf ⟨z,hz⟩)
  simpa [S,Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective he

end
end PCAll
