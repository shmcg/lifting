module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# Symmetric sensitivity

A Boolean string is its support in `Fin n`. We count the changed inputs
for every fixed set of one or two flipped coordinates, then average over
the flip set. The profile is used only at weights between zero and n.
-/

namespace PHCC
namespace Influence

open Finset

variable {n s : ℕ}

/-- Flipping the coordinates of T replaces the input support by its
symmetric difference with T. -/
def flip (X T : Finset (Fin n)) := (X \ T) ∪ (T \ X)

/-- Number of inputs on which flipping T changes the function. -/
def changes (F : ℕ → Bool) (T : Finset (Fin n)) : ℕ :=
  #((univ : Finset (Fin n)).powerset.filter fun X => F #X ≠ F #(flip X T))

def jumps (F : ℕ → Bool) (n s : ℕ) :=
  (range (n - s + 1)).filter fun j => F j ≠ F (j + s)

def layerSum (F : ℕ → Bool) (n s : ℕ) :=
  ∑ j ∈ jumps F n s, (n - s).choose j

private theorem byWeight {α : Type*} (A : Finset α) (g : ℕ → ℕ) :
    (∑ B ∈ A.powerset, g #B) = ∑ j ∈ range (#A + 1), (#A).choose j * g j := by
  rw [sum_powerset]
  refine sum_congr rfl fun j _ => ?_
  simpa using sum_powersetCard j A g

private theorem splitCount (F : ℕ → Bool) (T : Finset (Fin n)) :
    changes F T = ∑ A ∈ (univ \ T).powerset, ∑ B ∈ T.powerset,
      if F (#A + #B) ≠ F (#A + (#T - #B)) then 1 else 0 := by
  rw [changes, card_filter, ← sum_product']
  refine sum_bij' (fun X _ => (X \ T, X ∩ T)) (fun P _ => P.1 ∪ P.2) ?_ ?_ ?_ ?_ ?_
  · intro X _
    simp only [mem_product, mem_powerset]
    exact ⟨sdiff_subset_sdiff (subset_univ X) (Subset.rfl), inter_subset_right⟩
  · intro P _
    exact mem_powerset.mpr (subset_univ _)
  · intro X _
    ext i
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  · rintro ⟨A, B⟩ h
    simp only [mem_product, mem_powerset] at h
    obtain ⟨ha, hb⟩ := h
    have hA : ∀ i ∈ A, i ∉ T := fun _ hi => (mem_sdiff.mp (ha hi)).2
    apply Prod.ext <;> ext i <;> simp only [mem_union, mem_sdiff, mem_inter] <;> grind
  · intro X _
    have h1 : #(X \ T) + #(X ∩ T) = #X := by
      have d : Disjoint (X \ T) (X ∩ T) := by
        exact disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hi).2 (mem_inter.mp hj).2
      rw [← card_union_of_disjoint d]
      congr 1
      ext i
      simp only [mem_union, mem_sdiff, mem_inter]
      tauto
    have h2 : #(flip X T) = #(X \ T) + (#T - #(X ∩ T)) := by
      have d : Disjoint (X \ T) (T \ X) := by
        exact disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
      have heq : T \ X = T \ (X ∩ T) := by
        ext i
        simp only [mem_sdiff, mem_inter]
        tauto
      rw [flip, card_union_of_disjoint d, heq, card_sdiff_of_subset inter_subset_right]
    simp only [h1, h2]

private theorem innerCount (F : ℕ → Bool) (T : Finset (Fin n))
    (hs : #T = 1 ∨ #T = 2) (a : ℕ) :
    (∑ B ∈ T.powerset, if F (a + #B) ≠ F (a + (#T - #B)) then 1 else 0) =
      if F a ≠ F (a + #T) then 2 else 0 := by
  rw [byWeight T (fun j => if F (a + j) ≠ F (a + (#T - j)) then 1 else 0)]
  rcases hs with h | h <;> rw [h] <;>
    simp [sum_range_succ, Nat.choose] <;> grind

/-- The exact number of changed inputs for each choice of flip set. -/
theorem changes_eq (F : ℕ → Bool) (T : Finset (Fin n))
    (hs : #T = 1 ∨ #T = 2) :
    changes F T = 2 * layerSum F n #T := by
  rw [splitCount]
  simp_rw [innerCount F T hs]
  rw [byWeight (univ \ T) (fun j => if F j ≠ F (j + #T) then 2 else 0)]
  rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin,
    layerSum, jumps, sum_filter, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split <;> simp [Nat.mul_comm]

/-- Number of pairs of a flip set of size s and an input whose value changes. -/
def jointCount (F : ℕ → Bool) (n s : ℕ) :=
  ∑ T ∈ (univ : Finset (Fin n)).powersetCard s, changes F T

/-- Formula (3) with denominators cleared. There are 2^n inputs and
n.choose s equally likely flip sets. -/
theorem sensitivity_count (F : ℕ → Bool) (hs : s = 1 ∨ s = 2) :
    n * jointCount F n s = n.choose s * (2 * n * layerSum F n s) := by
  unfold jointCount
  have h : ∀ T ∈ (univ : Finset (Fin n)).powersetCard s, changes F T = 2 * layerSum F n s := by
    intro T hT
    have hcard := (mem_powersetCard.mp hT).2
    rw [changes_eq F T (by rwa [hcard]), hcard]
  rw [sum_const_nat h, card_powersetCard, card_univ, Fintype.card_fin]
  ac_rfl

/-- n times the change probability under independent uniform input and flip set. -/
def sensitivity (F : ℕ → Bool) (n s : ℕ) : ℚ :=
  ↑(n * jointCount F n s) / ((2 : ℚ)^n * ↑(n.choose s))

theorem sensitivity_eq (F : ℕ → Bool) (hs : s = 1 ∨ s = 2) (hn : s ≤ n) :
    (2 : ℚ)^n * sensitivity F n s = 2 * n * layerSum F n s := by
  have hc : (↑(n.choose s) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  have hp : (2 : ℚ)^n ≠ 0 := pow_ne_zero _ (by decide)
  rw [sensitivity, sensitivity_count F hs, ← mul_div_assoc, div_eq_iff (mul_ne_zero hp hc)]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  rw [← mul_assoc, mul_comm ((2 : ℚ)^n * ↑(n.choose s))]

end Influence
end PHCC
