module

public import Lifting.FourBit.Signed.SignedRank
public import Lifting.FourBit.Signed.Knots
public import Mathlib.Data.Finset.Max

/-!
# A rank-two obstruction for nonconstant signs

Two words carrying opposite strict signs suffice. One choice of columns
gives the first word in three corners and the other word in the fourth.
This gives a nonzero determinant even when the number of alternations is
too small to use a full block of nine.
-/

@[expose] public section
noncomputable section
namespace FourBit.Signed
open Finset SOSLift.Gadget

/-- Every four-bit lift with two opposite prescribed signs has sign rank
at least two. No symmetry of the promise or function is needed. -/
theorem two_le_rank_of_opposite {n : ℕ} (f : Mask n → ℝ) {z w : Mask n}
    (hop : f z * f w < 0) (M : Matrix (Word n) (Word n) ℝ)
    (h : ∀ x y, f (word x y) ≠ 0 → 0 < f (word x y) * M x y) :
    2 ≤ M.rank := by
  let x (i : Fin 2) : Word n := fun _ => if i = 0 then 0 else 1
  let y (j : Fin 2) : Word n := fun k =>
    if z k then (if j = 0 ∨ w k then 0 else 1) else (if j = 0 ∨ !w k then 3 else 2)
  have corners (i j : Fin 2) : word (x i) (y j) = if i = 0 ∨ j = 0 then z else w := by
    funext k
    fin_cases i <;> fin_cases j <;> cases hz : z k <;> cases hw : w k <;>
      simp [word, bit, x, y, hz, hw]
  have hz : f z ≠ 0 := left_ne_zero_of_mul hop.ne
  have hw : f w ≠ 0 := right_ne_zero_of_mul hop.ne
  let A := M.submatrix x y
  have a (i j : Fin 2) (he : i = 0 ∨ j = 0) : 0 < f z * A i j := by
    simpa [A, corners, he, hz] using h (x i) (y j)
  have b : 0 < f w * A 1 1 := by
    simpa [A, corners, hw] using h (x 1) (y 1)
  have diag : A 0 0 * A 1 1 < 0 := by
    by_contra! hn
    have hneg := mul_nonpos_of_nonpos_of_nonneg hop.le hn
    have hpos := mul_pos (a 0 0 (Or.inl rfl)) b
    rw [mul_mul_mul_comm] at hpos
    exact hpos.not_ge hneg
  have off : 0 < A 0 1 * A 1 0 := by
    have hpos := mul_pos (a 0 1 (Or.inl rfl)) (a 1 0 (Or.inr rfl))
    rw [mul_mul_mul_comm] at hpos
    exact pos_of_mul_pos_right hpos (mul_self_nonneg _)
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    exact sub_ne_zero.mpr (diag.trans off).ne
  have hr : A.rank = 2 := by simpa using Matrix.rank_of_det_ne_zero hdet
  exact hr ▸ M.rank_submatrix_le x y

private theorem word_of_weight {n t : ℕ} (ht : t ≤ n) :
    ∃ z : Mask n, weight z = t := by
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq
    (show t ≤ (univ : Finset (Fin n)).card by simpa using ht)
  exact ⟨fun i => decide (i ∈ S), by
    simpa only [weight, decide_eq_true_eq, filter_mem_eq_inter, univ_inter] using hS⟩

/-- In the symmetric case the last two alternating knots have opposite signs. -/
theorem two_le_rank_of_alternates {n : ℕ} {T : Finset ℕ} (f : ℕ → ℝ)
    (hc : 2 ≤ T.card) (ht : ∀ t ∈ T, t ≤ n) (halt : alternates f T)
    (M : Matrix (Word n) (Word n) ℝ)
    (h : ∀ x y, f (weight (word x y)) ≠ 0 → 0 < f (weight (word x y)) * M x y) :
    2 ≤ M.rank := by
  have hT : T.Nonempty := card_pos.mp (by omega)
  let a := T.max' hT
  have ha := T.max'_mem hT
  have hU : (T.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
  let b := (T.erase a).max' hU
  have hb : b ∈ T.erase a := (T.erase a).max'_mem hU
  have ha' : T.filter (fun t => a < t) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht'
    obtain ⟨hm,he⟩ := mem_filter.mp ht'
    exact he.not_ge (le_max' T t hm)
  have hb' : T.filter (fun t => b < t) = {a} := by
    ext t
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨ht',hlt⟩
      by_contra hne
      exact hlt.not_ge (le_max' (T.erase a) t (mem_erase.mpr ⟨hne,ht'⟩))
    · rintro rfl
      exact ⟨ha, lt_of_le_of_ne (le_max' T b (mem_erase.mp hb).2) (mem_erase.mp hb).1⟩
  obtain ⟨z,hz⟩ := word_of_weight (ht a ha)
  obtain ⟨w,hw⟩ := word_of_weight (ht b (mem_erase.mp hb).2)
  refine two_le_rank_of_opposite (fun u : Mask n => f (weight u)) (z := z) (w := w) ?_ M h
  obtain ⟨σ, hs, he⟩ := halt
  have hn : σ ≠ 0 := by rintro rfl; norm_num at hs
  simp only [hz, hw, he a ha, he b (mem_erase.mp hb).2, ha', hb', card_empty,
    card_singleton, pow_zero, pow_one, mul_one, mul_neg]
  exact neg_neg_of_pos (mul_self_pos.mpr hn)

end FourBit.Signed
