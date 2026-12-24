module

public import Lifting.Collision.Model
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The witness-count matrix

There is one witness for each unordered set of k+1 distinct source indices
with a common logical word. A protocol can return the indices in any order.
-/
@[expose] public section
namespace Collision
open Finset
noncomputable section
variable {n ℓ : ℕ}

/-- Unordered witnesses, before any choice of listing for an output. -/
def witnesses (k : ℕ) (x y : Raw n ℓ) : Finset (Finset (Fin n)) :=
  (powersetCard (k+1) univ).filter fun S =>
    ∀ i ∈ S, ∀ j ∈ S, z x y i = z x y j

theorem witness_iff (k ℓ : ℕ) (x y : Raw (k*2^ℓ+1) ℓ)
    (w : Fin (k+1) ↪ Fin (k*2^ℓ+1)) :
    (univ.image w) ∈ witnesses k x y ↔ Problem k ℓ x y w := by
  rw [witnesses, mem_filter, mem_powersetCard, card_image_of_injective _ w.injective]
  constructor
  · intro hw i j
    exact hw.2 _ (mem_image_of_mem _ (mem_univ i)) _ (mem_image_of_mem _ (mem_univ j))
  · intro hw
    refine ⟨⟨subset_univ _,by simp⟩,?_⟩
    intro i hi j hj
    obtain ⟨i,-,rfl⟩ := mem_image.mp hi
    obtain ⟨j,-,rfl⟩ := mem_image.mp hj
    exact hw i j

theorem count_by_hole (k : ℕ) (x y : Raw n ℓ) :
    (witnesses k x y).card =
      ∑ h : Fin ℓ → Bool, (univ.filter fun i => z x y i = h).card.choose (k+1) := by
  let W (h : Fin ℓ → Bool) := powersetCard (k+1) (univ.filter fun i => z x y i = h)
  have eq : witnesses k x y = univ.biUnion W := by
    ext S
    rw [witnesses, mem_filter, mem_powersetCard, mem_biUnion]
    constructor
    · rintro ⟨⟨-,hs⟩,hf⟩
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < S.card by omega)
      exact ⟨z x y j,mem_univ _,mem_powersetCard.mpr
        ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,hf i hi j hj⟩,hs⟩⟩
    · rintro ⟨h,-,hS⟩
      obtain ⟨hsub,hs⟩ := mem_powersetCard.mp hS
      exact ⟨⟨subset_univ _,hs⟩,fun i hi j hj =>
        (mem_filter.mp (hsub hi)).2.trans (mem_filter.mp (hsub hj)).2.symm⟩
  have hd : (↑(univ : Finset (Fin ℓ → Bool)) : Set _).PairwiseDisjoint W := by
    intro a _ b _ hab
    refine disjoint_left.mpr ?_
    intro S hS hT
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hS
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    exact hab ((mem_filter.mp (hs hi)).2.symm.trans
      (mem_filter.mp ((mem_powersetCard.mp hT).1 hi)).2)
  rw [eq, card_biUnion hd]
  simp only [W,card_powersetCard]

end
end Collision
