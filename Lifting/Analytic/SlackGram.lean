import Lifting.Balanced.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination

/-! Positivity of the half-integral knapsack functional. For monomials of
one fixed size the Gram representation is the Newton expansion in the
intersection size. The equation on the sum of all bits extends it to the
entire low-degree space. -/
noncomputable section
namespace OddMid
open Finset
open scoped BigOperators Classical
variable {n d : ℕ}

abbrev Mask (n : ℕ) := Finset (Fin n)

/-- Fractional hypergeometric moments. -/
def mom (n : ℕ) (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => (r-j) * mom n r j / (n-j)

lemma mom_step (r : ℝ) {j : ℕ} (hj : j < n) :
    ((n:ℝ)-j) * mom n r (j+1) = (r-j) * mom n r j := by
  have h : (j:ℝ) < n := by exact_mod_cast hj
  rw [mom]
  field_simp

lemma mom_nonneg {j : ℕ} (hj : 2*j ≤ n) : 0 ≤ mom n ((n:ℝ)/2) j := by
  induction j with
  | zero => simp [mom]
  | succ j ih =>
    have h : 2*(j:ℝ) < n := by exact_mod_cast (show 2*j < n by omega)
    rw [mom]
    exact div_nonneg (mul_nonneg (by linarith) (ih (by omega))) (by linarith)

lemma sum_adjoin (s : Mask n) (f : Mask n → ℝ) (b : ℝ)
    (hf : ∀ i ∉ s, f (insert i s) = b) :
    (∑ i, f (insert i s)) = s.card * f s + ((n:ℝ)-s.card) * b := by
  have e (i : Fin n) : f (insert i s) = (if i ∈ s then f s - b else 0) + b := by
    by_cases hi : i ∈ s
    · simp [hi, insert_eq_of_mem hi]
    · simp [hi, hf i hi]
  simp only [e, sum_add_distrib, sum_ite_mem, univ_inter, sum_const,
    card_fin, nsmul_eq_mul]
  ring

lemma mom_sum (s : Mask n) (hs : s.card < n) (r : ℝ) :
    (∑ i, mom n r (insert i s).card) = r * mom n r s.card := by
  rw [sum_adjoin s (fun t => mom n r t.card) (mom n r (s.card+1))
    (fun i hi => by rw [card_insert_of_notMem hi]), mom_step r hs]
  ring

/-- The kth forward difference at j of the top-level kernel. -/
def diff (n d : ℕ) : ℕ → ℕ → ℝ
  | j, 0 => mom n ((n:ℝ)/2) (2*d-j)
  | j, k+1 => diff n d (j+1) k * ((n:ℝ)/2-k) / ((n:ℝ)-2*d+j+1)

lemma diff_nonneg (hn : 4*d ≤ n) (j k : ℕ) (h : j+k ≤ d) :
    0 ≤ diff n d j k := by
  have h₀ : 4*(d:ℝ) ≤ n := by exact_mod_cast hn
  induction k generalizing j with
  | zero =>
    rw [diff]
    exact mom_nonneg (by omega)
  | succ k ih =>
    have hk : (k:ℝ) ≤ d := by exact_mod_cast (show k ≤ d by omega)
    rw [diff]
    exact div_nonneg (mul_nonneg (ih _ (by omega)) (by linarith)) (by linarith)

lemma diff_ratio (hn : 4*d ≤ n) (j k : ℕ) (h : j+k < d) :
    diff n d j k * ((n:ℝ)-2*d+j+1) =
      diff n d (j+1) k * ((n:ℝ)/2-2*d+j+k+1) := by
  have h₀ : 4*(d:ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0:ℝ) ≤ d := by positivity
  induction k generalizing j with
  | zero =>
    rw [diff, diff, show 2*d-j = 2*d-(j+1)+1 by omega]
    have hr : ((2*d-(j+1):ℕ):ℝ) = 2*d-(j+1) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    have ht := mom_step ((n:ℝ)/2) (show 2*d-(j+1) < n by omega)
    rw [hr] at ht
    push_cast
    linarith
  | succ k ih =>
    have ha : (0:ℝ) < (n:ℝ)-2*d+j+1 := by linarith
    have hb : (0:ℝ) < (n:ℝ)-2*d+(j+1)+1 := by linarith
    have ht := ih (j+1) (by omega)
    push_cast at ht
    simp only [diff]
    push_cast
    field_simp
    linear_combination 4 * ((n:ℝ)/2-k) * ht

lemma diff_step (hn : 4*d ≤ n) (j k : ℕ) (h : j+k < d) :
    diff n d j k + diff n d j (k+1) = diff n d (j+1) k := by
  have h₀ : 4*(d:ℝ) ≤ n := by exact_mod_cast hn
  have ha : (0:ℝ) < (n:ℝ)-2*d+j+1 := by linarith
  rw [show diff n d j (k+1) = diff n d (j+1) k * ((n:ℝ)/2-k) / ((n:ℝ)-2*d+j+1) from rfl]
  field_simp
  linarith [diff_ratio hn j k h]

lemma newton (hn : 4*d ≤ n) (s : Mask n) (j : ℕ) (hs : j+s.card ≤ d) :
    (∑ u ∈ s.powerset, diff n d j u.card) = diff n d (j+s.card) 0 := by
  induction s using Finset.induction_on generalizing j with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hs ⊢
    rw [sum_powerset_insert hi, ← sum_add_distrib, show j + (s.card+1) = (j+1)+s.card by omega,
      ← ih (j+1) (by omega)]
    apply sum_congr rfl
    intro u hu
    have h := mem_powerset.mp hu
    have h' := card_le_card h
    rw [card_insert_of_notMem (show i ∉ u from fun hiu => hi (h hiu))]
    exact diff_step hn _ _ (by omega)

def topVec (d : ℕ) (s u : Mask n) : ℝ :=
  if u ⊆ s then √(diff n d 0 u.card) else 0

lemma top_gram (hn : 4*d ≤ n) (s t : Mask n) (hs : s.card = d) (ht : t.card = d) :
    (∑ u, topVec d s u * topVec d t u) = mom n ((n:ℝ)/2) (s ∪ t).card := by
  have hl := card_le_card (inter_subset_left (s₁:=s) (s₂:=t))
  calc
    _ = ∑ u ∈ (s ∩ t).powerset, diff n d 0 u.card := by
      rw [← univ_inter ((s ∩ t).powerset), ← sum_ite_mem]
      apply sum_congr rfl
      intro u _
      by_cases hus : u ⊆ s
      · by_cases hut : u ⊆ t
        · have h' := card_le_card hus
          simp only [topVec, mem_powerset, subset_inter_iff,
            hus, hut, and_self, ite_true]
          exact Real.mul_self_sqrt (diff_nonneg hn _ _ (by omega))
        · simp [topVec, hut, subset_inter_iff]
      · simp [topVec, hus, subset_inter_iff]
    _ = _ := by
      rw [newton hn _ 0 (by omega), zero_add, diff]
      have h := card_union_add_card_inter s t
      rw [show 2*d-(s ∩ t).card = (s ∪ t).card by omega]

end OddMid
