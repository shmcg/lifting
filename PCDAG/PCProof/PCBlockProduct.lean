import PCProof.PCBlock
import PCProof.PCTransfer
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Tensoring signed block weights

The projection is tailored to one target term. For every other term it
retains only dependence on blocks with at least b pinned positions.
Nonzero values always lift to compatible inputs, even over finite fields.
-/
namespace PCAll.Block
open Finset
open scoped Classical
noncomputable section

variable {I : Type}

def out (b : ℕ) (x : I × Fin (3*b) → Bool) : I → Bool :=
  fun i => bit b (fun j => x (i,j))

variable [Fintype I] [DecidableEq I]

private def pins {b : ℕ} (S : Finset (I × Fin (3*b))) (i : I) :=
  univ.filter fun j => (i,j) ∈ S

def heavy (b : ℕ) (S : Finset (I × Fin (3*b))) : Finset I :=
  univ.filter fun i => b ≤ (pins S i).card

theorem heavy_card {b : ℕ} (hb : 0 < b) (S : Finset (I × Fin (3*b))) :
    (heavy b S).card ≤ S.card / b := by
  rw [Nat.le_div_iff_mul_le hb]
  calc
    _ = ∑ _ ∈ heavy b S, b := by simp
    _ ≤ ∑ i ∈ heavy b S, (S.filter fun t => t.1 = i).card := by
      apply sum_le_sum
      intro i hi
      apply (mem_filter.mp hi).2.trans
      apply card_le_card_of_injOn (fun j => (i,j))
      · exact fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).2,rfl⟩
      · exact fun _ _ _ _ e => congrArg Prod.snd e
    _ ≤ S.card := by
      rw [sum_card_fiberwise_eq_card_filter S (heavy b S) Prod.fst]
      exact card_filter_le _ _

theorem heavy_mono {b : ℕ} {S T : Finset (I × Fin (3*b))} (h : S ⊆ T) :
    heavy b S ⊆ heavy b T := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans (card_le_card ?_)⟩
  exact fun j hj => mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp hj).2⟩

variable {b : ℕ} {K : Type} [Field K]

private def tensorMap (w : I → Bool → (Fin (3*b) → Bool) → K) :
    ((I × Fin (3*b) → Bool) → K) →ₗ[K] ((I → Bool) → K) where
  toFun f z := ∑ v : I → Fin (3*b) → Bool, (∏ i, w i (z i) (v i)) * f (Function.uncurry v)
  map_add' f g := by
    funext z
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a f := by
    funext z
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro v _
    ring

private theorem split_cube (K : Type) [Field K] (T : Finset (I × Fin (3*b)))
    (y : I × Fin (3*b) → Bool) (v : I → Fin (3*b) → Bool) :
    PCL.cube K T y (Function.uncurry v) =
      ∏ i, PCL.cube K (pins T i) (fun j => y (i,j)) (v i) := by
  by_cases h : ∀ a ∈ T, Function.uncurry v a = y a
  · rw [PCL.cube, if_pos h]
    symm
    apply prod_eq_one
    intro i _
    rw [PCL.cube, if_pos]
    exact fun j hj => h (i,j) (mem_filter.mp hj).2
  · rw [PCL.cube, if_neg h]
    push Not at h
    obtain ⟨⟨i,j⟩,hj,he⟩ := h
    symm
    apply prod_eq_zero (mem_univ i)
    exact if_neg (fun h => he (h j (mem_filter.mpr ⟨mem_univ _,hj⟩)))

private theorem tensorMap_cube (w : I → Bool → (Fin (3*b) → Bool) → K)
    (T : Finset (I × Fin (3*b))) (y : I × Fin (3*b) → Bool) (z : I → Bool) :
    tensorMap w (PCL.cube K T y) z =
      ∏ i, ∑ v, w i (z i) v * PCL.cube K (pins T i) (fun j => y (i,j)) v := by
  rw [Fintype.prod_sum (κ := fun _ : I => Fin (3*b) → Bool)]
  change (∑ v : I → Fin (3*b) → Bool,
    (∏ i, w i (z i) (v i)) * PCL.cube K T y (Function.uncurry v)) = _
  exact sum_congr rfl fun v _ => by rw [split_cube, prod_mul_distrib]

/-- Send the chosen cube to its heavy-block indicator. All other cubes
retain a support witness and dependence only on their heavy blocks. -/
theorem project {b : ℕ} (hb : 0 < b) (K : Type) [Field K]
    (S : Finset (I × Fin (3*b))) (x : I × Fin (3*b) → Bool) :
    ∃ F : ((I × Fin (3*b) → Bool) → K) →ₗ[K] ((I → Bool) → K),
      F (PCL.cube K S x) = PCL.cube K (heavy b S) (out b x) ∧
      ∀ T y, (∀ z z', (∀ i ∈ heavy b T, z i = z' i) →
        F (PCL.cube K T y) z = F (PCL.cube K T y) z') ∧
        (∀ z, F (PCL.cube K T y) z ≠ 0 →
          ∃ w, (∀ i ∈ T, w i = y i) ∧ out b w = z) := by
  choose w support light target using
    (fun i => weights hb K (pins S i) (fun j => x (i,j)))
  refine ⟨tensorMap w, ?_, fun T y => ⟨?_,?_⟩⟩
  · funext z
    rw [tensorMap_cube, PCL.cube]
    by_cases h : ∀ i ∈ heavy b S, z i = out b x i
    · rw [if_pos h]
      apply prod_eq_one
      intro i _
      rw [target i]
      split
      next hi => exact if_pos (h i (mem_filter.mpr ⟨mem_univ _,hi⟩))
      next => rfl
    · rw [if_neg h]
      push Not at h
      obtain ⟨i,hi,he⟩ := h
      apply prod_eq_zero (mem_univ i)
      rw [target i, if_pos (mem_filter.mp hi).2]
      exact if_neg he
  · intro z z' he
    rw [tensorMap_cube, tensorMap_cube]
    apply prod_congr rfl
    intro i _
    by_cases hi : b ≤ (pins T i).card
    · rw [he i (mem_filter.mpr ⟨mem_univ _,hi⟩)]
    · have hl := light i (pins T i) (fun j => y (i,j)) (lt_of_not_ge hi)
      cases z i <;> cases z' i <;> first | rfl | exact hl | exact hl.symm
  · intro z hz
    change (∑ v : I → Fin (3*b) → Bool,
      (∏ i, w i (z i) (v i)) * PCL.cube K T y (Function.uncurry v)) ≠ 0 at hz
    obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero hz
    refine ⟨Function.uncurry v, ?_, ?_⟩
    · by_contra h
      rw [PCL.cube, if_neg h, mul_zero] at hv
      exact hv rfl
    · funext i
      apply support i (z i) (v i)
      intro hi
      rw [prod_eq_zero (mem_univ i) hi, zero_mul] at hv
      exact hv rfl

end
end PCAll.Block
