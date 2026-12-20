import PCProof.SquareCount
import PCProof.UniformBase

/-!
# Cartesian squaring

A graph on t vertices with O(t) edges can be specified by its full incidence
table in O(t²) bits. It is reused on each row and each column of a t by t grid.
This provides t² vertices with a linear-sized description of their graph.
-/
namespace PCL.Square
open Finset

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def star (A : V → Finset I) (w : V × V) : Finset (Bool × V × I) :=
  ((A w.2).image fun e => (false,w.1,e)) ∪
  ((A w.1).image fun e => (true,w.2,e))

omit [Fintype V] [Fintype I] in
lemma hor (A : V → Finset I) (k i j : V) (e : I) :
    (false,k,e) ∈ star A (i,j) ↔ i = k ∧ e ∈ A j := by
  simp [star,and_comm]

omit [Fintype V] [Fintype I] in
lemma ver (A : V → Finset I) (k i j : V) (e : I) :
    (true,k,e) ∈ star A (i,j) ↔ j = k ∧ e ∈ A i := by
  simp [star,and_comm]

omit [Fintype V] [Fintype I] in
lemma degree (A : V → Finset I) (degrees : ∀ i, (A i).card ≤ 50176) (w : V × V) :
    (star A w).card ≤ 100352 := by
  unfold star
  exact (card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (degrees _)) (card_image_le.trans (degrees _)))

lemma cut_row (A : V → Finset I) (S : Finset (V × V)) (i : V) (e : I) :
    (false,i,e) ∈ cut (star A) S ↔ e ∈ cut A (row S i) := by
  simp only [cut,mem_filter,mem_univ,true_and]
  rw [← Fintype.sum_ite_mem S, Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp [hor, row, sum_filter]
  · intro j _ h
    simp [hor,h]

lemma cut_col (A : V → Finset I) (S : Finset (V × V)) (j : V) (e : I) :
    (true,j,e) ∈ cut (star A) S ↔ e ∈ cut A (col S j) := by
  simp only [cut,mem_filter,mem_univ,true_and]
  rw [← Fintype.sum_ite_mem S,Fintype.sum_prod_type,sum_comm]
  rw [sum_eq_single_of_mem j (mem_univ j)]
  · simp [ver, col, sum_filter]
  · intro i _ h
    simp [ver,h]

omit [Fintype I] in
lemma incidence (A : V → Finset I)
    (ev : ∀ e, (∑ v, if e ∈ A v then (1 : ZMod 2) else 0) = 0)
    (e : Bool × V × I) :
    (∑ v, if e ∈ star A v then (1 : ZMod 2) else 0) = 0 := by
  rcases e with ⟨b,i,e⟩
  rw [Fintype.sum_prod_type]
  cases b
  · rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [hor, ev]
    · intro j _ h
      simp [hor,h]
  · rw [sum_comm,sum_eq_single_of_mem i (mem_univ i)]
    · simp [ver, ev]
    · intro j _ h
      simp [ver,h]

lemma cut_card (A : V → Finset I) (S : Finset (V × V)) :
    (cut (star A) S).card =
      (∑ j, (cut A (col S j)).card) + ∑ i, (cut A (row S i)).card := by
  have h : (cut (star A) S).card =
      ∑ e, if e ∈ cut (star A) S then (1:ℕ) else 0 := by simp
  rw [h, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [Fintype.sum_prod_type,cut_col,cut_row]

variable {a : ℕ}

omit [DecidableEq V] in
lemma line_bound (A : V → Finset I) (ha : 0 < a)
    (hg : ∀ S : Finset V, 4*a ≤ S.card → S.card ≤ 44*a → a < (cut A S).card)
    (f : V → Finset V) (hm : a ≤ (mixed a f).card) :
    a*a < ∑ i, (cut A (f i)).card := by
  calc
    _ < a*(a+1) := Nat.mul_lt_mul_of_pos_left (by omega) ha
    _ ≤ (mixed a f).card * (a+1) := Nat.mul_le_mul_right _ hm
    _ = ∑ _i ∈ mixed a f, (a+1) := by simp
    _ ≤ ∑ i ∈ mixed a f, (cut A (f i)).card := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi).2
      exact hg _ h₁ h₂
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem gap (A : V → Finset I) (hv : Fintype.card V = 48*a) (ha : 0 < a)
    (hg : ∀ S : Finset V, 4*a ≤ S.card → S.card ≤ 44*a → a < (cut A S).card) :
    ShoreGap (star A) (a*a) := by
  intro S hS hcut
  rw [cut_card] at hcut
  rw [Fintype.card_prod,hv,show 48*a*(48*a) = 2304*(a*a) by ring] at hS ⊢
  by_contra! hS'
  rcases mixed_lines hv ha S (by omega) (by omega) with h|h
  · have := line_bound A ha hg _ h
    omega
  · have := line_bound A ha hg _ h
    omega

set_option maxRecDepth 20000 in
theorem exists_star (a : ℕ) (ha : 0 < a) :
    ∃ A : Fin (48*a) → Finset (Fin 1024 × Fin (48*a)),
      (∀ e, (∑ v, if e ∈ star A v then (1 : ZMod 2) else 0) = 0) ∧
      (∀ v, (star A v).card ≤ 100352) ∧ ShoreGap (star A) (a*a) := by
  obtain ⟨A,he,hd,hg⟩ := UniformBase.exists_star a ha
  exact ⟨A,incidence A he,degree A hd,gap A (Fintype.card_fin _) ha hg⟩

end PCL.Square
