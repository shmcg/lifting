import PCProof.TseitinSigns
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Mixed lines in a grid

A balanced subset of a square grid has many mixed rows or many mixed columns.
We use this to construct a quadratic-size graph from a linearly sized graph
whose full incidence matrix fits in the input length.
-/

namespace PCL.Square
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {a : ℕ}

def row (S : Finset (V × V)) (i : V) := univ.filter fun j => (i,j) ∈ S
def col (S : Finset (V × V)) (j : V) := univ.filter fun i => (i,j) ∈ S

def mixed (a : ℕ) (f : V → Finset V) : Finset V :=
  univ.filter fun i => 4*a ≤ (f i).card ∧ (f i).card ≤ 44*a

def large (a : ℕ) (f : V → Finset V) : Finset V :=
  univ.filter fun i => 44*a < (f i).card

def tiny (a : ℕ) (f : V → Finset V) : Finset V :=
  univ.filter fun i => (f i).card < 4*a

lemma row_sum (S : Finset (V × V)) :
    ∑ i, (row S i).card = S.card := by
  have h := Fintype.sum_prod_type
    (fun p : V × V => if p ∈ S then (1:ℕ) else 0)
  simp_rw [← sum_filter] at h
  simpa [row] using h.symm

lemma row_compl (S : Finset (V × V)) (i : V) :
    row Sᶜ i = (row S i)ᶜ := by ext; simp [row]

lemma col_compl (S : Finset (V × V)) (i : V) :
    col Sᶜ i = (col S i)ᶜ := by ext; simp [col]

lemma mixed_compl (hv : Fintype.card V = 48*a) (S : Finset (V × V)) :
    mixed a (row Sᶜ) = mixed a (row S) := by
  ext i
  have h := card_le_univ (row S i)
  simp [mixed,row_compl,card_compl,hv]
  omega

lemma tiny_compl (hv : Fintype.card V = 48*a) (S : Finset (V × V)) :
    tiny a (col Sᶜ) = large a (col S) := by
  ext i
  have h := card_le_univ (col S i)
  simp [tiny,large,col_compl,card_compl,hv]
  omega

lemma large_rows (hv : Fintype.card V = 48*a) (ha : 0 < a)
    (S : Finset (V × V)) (hs : 768*(a*a) ≤ S.card)
    (hm : (mixed a (row S)).card < a) :
    11*a ≤ (large a (row S)).card := by
  let M := mixed a (row S)
  let H := large a (row S)
  have hb : S.card ≤ Fintype.card V * (4*a) + M.card*(48*a) + H.card*(48*a) := by
    rw [← row_sum]
    calc
      _ ≤ ∑ i : V, (4*a + (if i ∈ M then 48*a else 0) +
           (if i ∈ H then 48*a else 0)) := by
        apply sum_le_sum
        intro i _
        have hi := card_le_univ (row S i)
        simp only [H,M,mixed,large,mem_filter,mem_univ,true_and]
        split_ifs <;> omega
      _ = _ := by
        simp [sum_add_distrib, smul_eq_mul]
  change 11*a ≤ H.card
  by_contra! hh
  have hm' : M.card * (48*a) ≤ a * (48*a) := Nat.mul_le_mul_right _ hm.le
  have hh' := Nat.mul_lt_mul_of_pos_right hh (show 0 < 48*a by omega)
  rw [hv] at hb
  ring_nf at hb hm' hh' hs
  omega

lemma rectangle_count (S : Finset (V × V)) (H C : Finset V) :
    ∑ i ∈ H, (C ∩ row S i).card = ∑ j ∈ C, (H ∩ col S j).card := by
  have h := Finset.sum_comm (s := H) (t := C)
    (f := fun i j => if (i,j) ∈ S then (1:ℕ) else 0)
  have hrow (i : V) : C ∩ row S i = C.filter (fun j => (i,j) ∈ S) := by
    ext; simp [row]
  have hcol (j : V) : H ∩ col S j = H.filter (fun i => (i,j) ∈ S) := by
    ext; simp [col]
  simp_rw [← sum_filter] at h
  simpa [hrow,hcol] using h

lemma tiny_cols (hv : Fintype.card V = 48*a) (ha : 0 < a)
    (S : Finset (V × V)) (hs : 768*(a*a) ≤ S.card)
    (hm : (mixed a (row S)).card < a) :
    (tiny a (col S)).card < 23*a := by
  let C := tiny a (col S)
  let H := large a (row S)
  have hh := large_rows hv ha S hs hm
  by_contra! hc
  change 23*a ≤ C.card at hc
  have hbad : 11*a*(19*a) ≤ 48*a*(4*a) := by
    calc
      _ ≤ H.card * (19*a) := Nat.mul_le_mul_right _ hh
      _ = ∑ _i ∈ H, 19*a := by simp
      _ ≤ ∑ i ∈ H, (C ∩ row S i).card := by
        apply sum_le_sum
        intro i hi
        have hhi : 44*a < (row S i).card := (mem_filter.mp hi).2
        have hi₁ := card_inter_add_card_union C (row S i)
        have hi₂ := card_le_univ (C ∪ row S i)
        omega
      _ = ∑ j ∈ C, (H ∩ col S j).card := rectangle_count _ _ _
      _ ≤ ∑ _j ∈ C, 4*a := by
        apply sum_le_sum
        intro j hj
        have hsmall : (col S j).card < 4*a := (mem_filter.mp hj).2
        exact (card_le_card inter_subset_right).trans hsmall.le
      _ = C.card * (4*a) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq hv)
  have hpos : 0 < a^2 := by positivity
  ring_nf at hbad
  omega

theorem mixed_lines (hv : Fintype.card V = 48*a) (ha : 0 < a)
    (S : Finset (V × V)) (hs : 768*(a*a) ≤ S.card) (ht : S.card ≤ 1536*(a*a)) :
    a ≤ (mixed a (row S)).card ∨ a ≤ (mixed a (col S)).card := by
  by_contra! h
  have hc := tiny_cols hv ha S hs h.1
  have hsc : 768*(a*a) ≤ Sᶜ.card := by
    rw [card_compl,Fintype.card_prod,hv,show 48*a*(48*a) = 2304*(a*a) by ring]
    omega
  have hh := tiny_cols hv ha Sᶜ hsc (by rw [mixed_compl hv]; exact h.1)
  rw [tiny_compl hv] at hh
  have hsub : univ ⊆ tiny a (col S) ∪ large a (col S) ∪ mixed a (col S) := by
    intro i _
    simp [tiny,large,mixed]
    omega
  have hU := card_le_card hsub
  rw [card_univ,hv] at hU
  have h₁ := card_union_le (tiny a (col S)) (large a (col S))
  have h₂ := card_union_le (tiny a (col S) ∪ large a (col S)) (mixed a (col S))
  omega

end PCL.Square
