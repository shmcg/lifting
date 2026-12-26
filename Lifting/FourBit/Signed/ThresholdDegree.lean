module

public import Lifting.FourBit.Signed.Threshold
public import Lifting.FourBit.Signed.Minor
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# From threshold degree to alternating layers

For a partial symmetric sign function, scan the prescribed weights in order.
When the sign changes at weight t, multiply by t − 1/2 minus the sum of the
input variables. This keeps the signs on earlier layers and reverses them
from t onward. The number of factors counts the changes, even on a sparse promise.
-/

@[expose] public section

noncomputable section

namespace FourBit.Signed

open Finset MvPolynomial SOSLift.Gadget

variable {n d : ℕ}

/-- No real polynomial of total degree below d realizes the prescribed signs
on Boolean inputs. Zero values of the weight profile are outside the promise. -/
def ThresholdDegreeGE (n d : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ p : MvPolynomial (Fin n) ℝ,
    (∀ z : Mask n, f (weight z) ≠ 0 →
      0 < f (weight z) * eval (fun i => if z i then 1 else 0) p) →
    d ≤ p.totalDegree

private def layerFactor (n t : ℕ) : MvPolynomial (Fin n) ℝ :=
  C ((t : ℝ) - 1/2) - ∑ i, X i

private lemma layerFactor_degree (n t : ℕ) : (layerFactor n t).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_C]; exact Nat.zero_le _
  · exact totalDegree_finsetSum_le fun _ _ => (totalDegree_X _).le

private lemma layerFactor_eval (z : Mask n) (t : ℕ) :
    eval (fun i => if z i then (1 : ℝ) else 0) (layerFactor n t) =
      (t : ℝ) - 1/2 - weight z := by
  rw [layerFactor, map_sub, eval_C, map_sum, weight_eq_sum]
  simp only [eval_X, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private lemma alternating_poly (n : ℕ) (f : ℕ → ℝ) (S : Finset ℕ)
    (hne : S.Nonempty) (hf : ∀ t ∈ S, f t = 1 ∨ f t = -1) :
    ∃ (T : Finset ℕ) (σ : ℝ) (p : MvPolynomial (Fin n) ℝ),
      T ⊆ S ∧ σ = f (S.max' hne) ∧
      (∀ t ∈ T, f t = σ * (-1 : ℝ) ^ (T.filter (fun u => t < u)).card) ∧
      p.totalDegree + 1 ≤ T.card ∧
      (∀ z : Mask n, weight z ∈ S →
        0 < f (weight z) * eval (fun i => if z i then 1 else 0) p) ∧
      (∀ z : Mask n, (∀ t ∈ S, t < weight z) →
        0 < σ * eval (fun i => if z i then 1 else 0) p) := by
  induction S using Finset.induction_on_max with
  | empty => simp at hne
  | insert t S ht ih =>
    have hmax : (insert t S).max' hne = t := by
      apply le_antisymm
      · apply max'_le
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact le_rfl
        · exact (ht x hx).le
      · exact le_max' _ _ (mem_insert_self ..)
    have hft := hf t (mem_insert_self ..)
    rcases S.eq_empty_or_nonempty with rfl | hs
    · refine ⟨{t}, f t, C (f t), by simp, by rw [hmax], ?_, by simp, ?_, ?_⟩
      · simp [Finset.filter_singleton]
      · intro z hz
        have he : weight z = t := by simpa using hz
        rw [he, eval_C]
        rcases hft with h | h <;> norm_num [h]
      · intro z _
        rw [eval_C]
        rcases hft with h | h <;> norm_num [h]
    have hfS : ∀ w ∈ S, f w = 1 ∨ f w = -1 :=
      fun w hw => hf w (mem_insert_of_mem hw)
    obtain ⟨T,σ,p,hT,hσ,halt,hdeg,hp,htail⟩ := ih hs hfS
    have hsσ : σ = 1 ∨ σ = -1 := hσ.symm ▸ hfS _ (max'_mem S hs)
    by_cases heq : f t = σ
    · refine ⟨T, σ, p, hT.trans (subset_insert ..), by rw [hmax, heq], halt, hdeg, ?_, ?_⟩
      · intro z hz
        rcases mem_insert.mp hz with h | h
        · rw [h, heq]
          exact htail z (by rw [h]; exact ht)
        · exact hp z h
      · exact fun z hz => htail z (fun w hw => hz _ (mem_insert_of_mem hw))
    have hneg : f t = -σ := by rcases hft with h | h <;> rcases hsσ with h' | h' <;> grind
    have hnot : t ∉ T := fun h => lt_irrefl t (ht t (hT h))
    have hafter (z : Mask n) (hz : t ≤ weight z) :
        0 < -σ * eval (fun i => if z i then 1 else 0) (p * layerFactor n t) := by
      have hn : (t : ℝ) - 1/2 - weight z < 0 := by
        linarith [show (t : ℝ) ≤ weight z by exact_mod_cast hz]
      rw [map_mul, layerFactor_eval, ← mul_assoc, neg_mul]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos (htail z
        (fun w hw => (ht w hw).trans_le hz))) hn
    refine ⟨insert t T, -σ, p * layerFactor n t, insert_subset_insert _ hT,
      by rw [hmax, hneg], ?_, ?_, ?_, ?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · have hz : T.filter (fun u => w < u) = ∅ :=
          filter_eq_empty_iff.mpr fun u hu => (ht u (hT hu)).not_gt
        simp [filter_insert, hz, hneg]
      · have hwt := ht w (hT hw)
        rw [filter_insert, ite_eq_left hwt, card_insert_of_notMem
          (fun h => hnot (mem_filter.mp h).1), pow_succ, halt w hw]
        ring
    · rw [card_insert_of_notMem hnot]
      have hd := (totalDegree_mul p (layerFactor n t)).trans
        (Nat.add_le_add_left (layerFactor_degree n t) p.totalDegree)
      omega
    · intro z hz
      rcases mem_insert.mp hz with h | h
      · rw [h, hneg]
        exact hafter z h.ge
      · have hl : (weight z : ℝ) + 1 ≤ t := by exact_mod_cast ht _ h
        rw [map_mul, layerFactor_eval, ← mul_assoc]
        exact mul_pos (hp z h) (by linarith)
    · exact fun z hz => hafter z (hz t (mem_insert_self ..)).le

/-- A threshold-degree lower bound forces at least d+1 alternating layers. -/
theorem threshold_alternation {f : ℕ → ℝ}
    (hf : ∀ w ≤ n, f w ≠ 0 → f w = 1 ∨ f w = -1)
    (hne : ∃ w ≤ n, f w ≠ 0) (hd : ThresholdDegreeGE n d f) :
    ∃ T : Finset ℕ, d+1 ≤ T.card ∧ (∀ w ∈ T, w ≤ n) ∧ alternates f T := by
  let S := (range (n+1)).filter (fun w => f w ≠ 0)
  have mem (w : ℕ) : w ∈ S ↔ w ≤ n ∧ f w ≠ 0 := by simp [S]
  obtain ⟨w,hw,hfw⟩ := hne
  have hs : S.Nonempty := ⟨w,(mem w).mpr ⟨hw,hfw⟩⟩
  have hfS (t : ℕ) (ht : t ∈ S) : f t = 1 ∨ f t = -1 :=
    hf t ((mem t).mp ht).1 ((mem t).mp ht).2
  obtain ⟨T,σ,p,hT,hσ,halt,hdeg,hp,_⟩ := alternating_poly n f S hs hfS
  have hlow := hd p (fun z hz => hp z ((mem _).mpr ⟨weight_le z, hz⟩))
  refine ⟨T, by omega, fun u hu => ((mem _).mp (hT hu)).1, σ, ?_, halt⟩
  rw [hσ]
  rcases hfS _ (max'_mem S hs) with h | h <;> simp [h]

/-- For any partial symmetric sign function on a nonempty union of layers, a
threshold-degree lower bound of d implies a sign-rank lower bound of 2^⌊d/9⌋
on its four-bit lift. No sign constraint is imposed off the promise. -/
theorem thresholdDegreeRank {f : ℕ → ℝ}
    (hf : ∀ w ≤ n, f w ≠ 0 → f w = 1 ∨ f w = -1)
    (hne : ∃ w ≤ n, f w ≠ 0) (hd : ThresholdDegreeGE n d f)
    (M : Matrix (Word n) (Word n) ℝ)
    (h : ∀ x y, f (weight (word x y)) ≠ 0 → 0 < f (weight (word x y)) * M x y) :
    (2 : ℝ) ^ (d/9) ≤ M.rank := by
  obtain ⟨T,hT,ht,halt⟩ := threshold_alternation hf hne hd
  have hc : T.card = (T.card - 1) + 1 := by omega
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (Nat.div_le_div_right (by omega : d ≤ T.card - 1))).trans
      (thresholdRank f hf hc ht halt M h)

/-- Positive threshold degree always forces rank at least two, even below
the first complete block of nine alternating steps. -/
theorem thresholdDegreeRank_two {f : ℕ → ℝ}
    (hf : ∀ w ≤ n, f w ≠ 0 → f w = 1 ∨ f w = -1)
    (hne : ∃ w ≤ n, f w ≠ 0) (hd : ThresholdDegreeGE n d f) (hpos : 1 ≤ d)
    (M : Matrix (Word n) (Word n) ℝ)
    (h : ∀ x y, f (weight (word x y)) ≠ 0 → 0 < f (weight (word x y)) * M x y) :
    2 ≤ M.rank := by
  obtain ⟨T,hT,ht,halt⟩ := threshold_alternation hf hne hd
  exact two_le_rank_of_alternates f (by omega : 2 ≤ T.card) ht halt M h

end FourBit.Signed
