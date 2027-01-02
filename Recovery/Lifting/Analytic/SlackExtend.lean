import Lifting.Analytic.SlackGram

/-! Lifting an arbitrary row to the rows of maximal degree. -/
noncomputable section
namespace OddMid
open Finset
open scoped BigOperators Classical
variable {n d : ℕ}

abbrev Top (n d : ℕ) := {s : Mask n // s.card = d}

def K (s t : Mask n) : ℝ := mom n ((n:ℝ)/2) (s ∪ t).card

lemma K_comm (s t : Mask n) : K s t = K t s := by rw [K,K,union_comm]

lemma lower_row (hn : 4*d ≤ n) (s t : Mask n) (hs : s.card < d) (ht : t.card ≤ d) :
    (∑ i ∈ univ \ s, K (insert i s) t) = ((n:ℝ)/2-s.card) * K s t := by
  have hst := card_union_le s t
  have he : (∑ i, K (insert i s) t) = ((n:ℝ)/2) * K s t := by
    simp only [K, insert_union]
    exact mom_sum _ (by omega) _
  have he' : (∑ i ∈ s, K (insert i s) t) = s.card * K s t := by
    rw [sum_congr rfl (show ∀ i ∈ s, K (insert i s) t = K s t from
      fun i hi => by rw [insert_eq_of_mem hi]),sum_const,nsmul_eq_mul]
  rw [← sum_sdiff (subset_univ s), he'] at he
  linarith

lemma span_row (hn : 4*d ≤ n) (s : Mask n) (hs : s.card ≤ d) :
    ∃ c : Top n d → ℝ, ∀ t : Mask n, t.card ≤ d →
      (∑ a, c a * K a.val t) = K s t := by
  by_cases he : s.card = d
  · refine ⟨fun a => if a = ⟨s,he⟩ then 1 else 0, fun t _ => ?_⟩
    simp
  have hlt : s.card < d := by omega
  have hr : 0 < ((n:ℝ)/2-s.card) := by
    have h : 2*(s.card:ℝ) < n := by exact_mod_cast (show 2*s.card < n by omega)
    linarith
  have hc (i : Fin n) : ∃ c : Top n d → ℝ, ∀ t : Mask n, t.card ≤ d →
      i ∈ univ \ s → (∑ a, c a * K a.val t) = K (insert i s) t := by
    by_cases hi : i ∈ s
    · exact ⟨fun _ => 0, fun t _ hi' => ((mem_sdiff.mp hi').2 hi).elim⟩
    obtain ⟨c,hc⟩ := span_row hn (insert i s) (by rw [card_insert_of_notMem hi]; omega)
    exact ⟨c,fun t h _ => hc _ h⟩
  choose c hc using hc
  refine ⟨fun a => (∑ i ∈ univ \ s, c i a) / ((n:ℝ)/2-s.card),fun t ht => ?_⟩
  simp only [div_eq_inv_mul, mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm, sum_congr rfl (fun i hi => hc i _ ht hi), lower_row hn s t hlt ht]
  rw [← div_eq_inv_mul (n:ℝ) 2]
  exact inv_mul_cancel_left₀ hr.ne' _
termination_by d - s.card
decreasing_by rw [card_insert_of_notMem hi]; omega

/-- Vectors representing the moments of all products through degree 2d. -/
theorem middle_gram (hn : 4*d ≤ n) :
    ∃ V : Mask n → Mask n → ℝ, ∀ s t : Mask n, s.card ≤ d → t.card ≤ d →
      (∑ u, V s u * V t u) = K s t := by
  have h (s : Mask n) : ∃ c : Top n d → ℝ, ∀ t : Mask n, s.card ≤ d → t.card ≤ d →
      (∑ a, c a * K a.val t) = K s t := by
    by_cases hs : s.card ≤ d
    · obtain ⟨c,hc⟩ := span_row hn s hs
      exact ⟨c,fun t _ ht => hc _ ht⟩
    · exact ⟨fun _ => 0, fun t h _ => (hs h).elim⟩
  choose c hc using h
  let V := fun (s u : Mask n) => ∑ a : Top n d, c s a * topVec d a.val u
  have htop (s : Mask n) (hs : s.card ≤ d) (b : Top n d) :
      (∑ u, V s u * topVec d b.val u) = K s b.val := by
    unfold V
    simp only [sum_mul, mul_assoc]
    rw [sum_comm, ← hc _ _ hs b.property.le]
    apply sum_congr rfl
    intro a _
    rw [← mul_sum, top_gram hn _ _ a.property b.property]
    rfl
  refine ⟨V,fun s t hs ht => ?_⟩
  calc
    _ = ∑ u, ∑ a : Top n d, c t a * (V s u * topVec d a.val u) := by
      simp only [mul_left_comm (c t _) (V s _), ← mul_sum]
      rfl
    _ = _ := by
      rw [sum_comm, K_comm, ← hc _ _ ht hs]
      apply sum_congr rfl
      intro a _
      rw [← mul_sum, htop s hs a, K_comm]

end OddMid
