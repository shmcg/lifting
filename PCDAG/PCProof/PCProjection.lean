import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Certificates in random projections

A direct induction for the random projection lemma of *Constant-size lifting
for polynomial calculus degree*. One averages over both the revealed set and
the sampled table. The induction uses four smaller families, the two sections,
their union and their intersection, without an intermediate thinning step.
-/

namespace PCAll
noncomputable section

open Function Finset
open scoped Classical

variable {V : Type}

/-- A width-at-most-k cube through y in the projection of B onto P. The
witness z completing the table can depend on all the free bits of w. -/
def Cert (B : Set (V → Bool)) (P : Finset V) (y : V → Bool) (k : ℕ) : Prop :=
  ∃ T : Finset V, T ⊆ P ∧ T.card ≤ k ∧
    ∀ w : V → Bool, (∀ i ∈ T, w i = y i) → ∃ z ∈ B, ∀ i ∈ P, z i = w i

variable {B D : Set (V → Bool)} {P : Finset V} {y : V → Bool} {k : ℕ}
    {a p : ℝ}

theorem Cert.exists (hy : y ∈ B) (P : Finset V) : ∃ k, Cert B P y k :=
  ⟨P.card, P, Subset.rfl, le_rfl, fun _ hw => ⟨y, hy, fun i hi => (hw i hi).symm⟩⟩

theorem Cert.mono (h : Cert B P y k) (hBD : B ⊆ D) : Cert D P y k := by
  obtain ⟨T, hT, hk, hl⟩ := h
  refine ⟨T, hT, hk, fun w hw => ?_⟩
  obtain ⟨z, hz, he⟩ := hl w hw
  exact ⟨z, hBD hz, he⟩

/-- Minimum width in the projection. We take zero off B. -/
def width (B : Set (V → Bool)) (P : Finset V) (y : V → Bool) : ℕ :=
  if h : y ∈ B then Nat.find (Cert.exists h P) else 0

theorem width_spec (hy : y ∈ B) : Cert B P y (width B P y) := by
  rw [width, dif_pos hy]
  exact Nat.find_spec (Cert.exists hy P)

theorem Cert.width_le (h : Cert B P y k) (hy : y ∈ B) : width B P y ≤ k := by
  rw [width, dif_pos hy]
  exact Nat.find_min' _ h

/-- Exponential cost, counted only if y belongs to B. -/
def cost (a : ℝ) (B : Set (V → Bool)) (P : Finset V) (y : V → Bool) : ℝ :=
  if y ∈ B then a ^ width B P y else 0

theorem cost_nonneg (ha : 1 ≤ a) (B : Set (V → Bool)) (P : Finset V) (y : V → Bool) :
    0 ≤ cost a B P y := by
  have : 0 ≤ a := by linarith
  unfold cost
  split <;> positivity

private theorem cost_le (ha : 1 ≤ a) (hy : y ∈ B) (hBD : B ⊆ D) :
    cost a D P y ≤ cost a B P y := by
  rw [cost, cost, if_pos hy, if_pos (hBD hy)]
  exact pow_le_pow_right₀ ha (((width_spec hy).mono hBD).width_le (hBD hy))

variable [DecidableEq V] {i : V} {b : Bool}

def slice (B : Set (V → Bool)) (i : V) (b : Bool) : Set (V → Bool) :=
  {z | update z i b ∈ B}

private theorem off_bit (hi : i ∉ P) {T : Finset V} (hT : T ⊆ P)
    {w : V → Bool} (hw : ∀ j ∈ T, w j = update y i b j) :
    ∀ j ∈ T, w j = y j := by
  intro j hj
  rw [hw j hj, update_of_ne (show j ≠ i from fun e => hi (e ▸ hT hj))]

/-- With the bit erased, either section can complete a projected table. -/
theorem Cert.erase_bit (hi : i ∉ P)
    (h : Cert (slice B i false ∪ slice B i true) P y k) :
    Cert B P (update y i b) k := by
  obtain ⟨T, hT, hk, hl⟩ := h
  refine ⟨T, hT, hk, fun w hw => ?_⟩
  obtain ⟨z, hz, he⟩ := hl w (off_bit hi hT hw)
  have hh : ∃ u, update z i u ∈ B := hz.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  obtain ⟨u, hu⟩ := hh
  refine ⟨update z i u, hu, fun j hj => ?_⟩
  rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)), he j hj]

/-- Fix a retained bit, paying one more literal. -/
theorem Cert.fix_bit (hi : i ∉ P) (h : Cert (slice B i b) P y k) :
    Cert B (insert i P) (update y i b) (k + 1) := by
  obtain ⟨T, hT, hk, hl⟩ := h
  refine ⟨insert i T, insert_subset_insert i hT,
    (card_insert_le _ _).trans (Nat.succ_le_succ hk), fun w hw => ?_⟩
  obtain ⟨z, hz, he⟩ := hl w (off_bit (b := b) (y := y) hi hT
    (fun j hj => hw j (mem_insert_of_mem hj)))
  refine ⟨update z i b, hz, fun j hj => ?_⟩
  rcases mem_insert.mp hj with rfl | hj
  · rw [hw _ (mem_insert_self _ _), update_self, update_self]
  · rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)), he j hj]

/-- A certificate for the intersection lets the retained bit vary freely. -/
theorem Cert.free_bit (hi : i ∉ P)
    (h : Cert (slice B i false ∩ slice B i true) P y k) :
    Cert B (insert i P) (update y i b) k := by
  obtain ⟨T, hT, hk, hl⟩ := h
  refine ⟨T, hT.trans (subset_insert _ _), hk, fun w hw => ?_⟩
  obtain ⟨z, hz, he⟩ := hl w (off_bit hi hT hw)
  refine ⟨update z i (w i), ?_, fun j hj => ?_⟩
  · cases w i
    · exact hz.1
    · exact hz.2
  · rcases mem_insert.mp hj with rfl | hj
    · exact update_self _ _ _
    · rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)), he j hj]

private def stepCost (p a : ℝ) (B : Set (V → Bool)) (i : V) (P : Finset V)
    (y : V → Bool) : ℝ :=
  (1-p) * cost a B P y + p * cost a B (insert i P) y

private theorem step_absent (hy : y ∉ slice B i b) :
    stepCost p a B i P (update y i b) = 0 := by
  change update y i b ∉ B at hy
  simp [stepCost, cost, hy]

private theorem step_fix (ha : 1 ≤ a) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hpa : 2 * p * a ≤ 1 - p) (hi : i ∉ P) (hy : y ∈ slice B i b) :
    stepCost p a B i P (update y i b) ≤
      (1-p) * cost a (slice B i false ∪ slice B i true) P y +
      (1-p)/2 * cost a (slice B i b) P y := by
  have hu : y ∈ slice B i false ∪ slice B i true := by
    cases b
    · exact Or.inl hy
    · exact Or.inr hy
  have ht : update y i b ∈ B := hy
  unfold stepCost
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hp')) ?_
  · rw [cost, cost, if_pos ht, if_pos hu]
    exact pow_le_pow_right₀ ha (((width_spec hu).erase_bit hi).width_le ht)
  calc
    _ ≤ p * (a * cost a (slice B i b) P y) := by
      apply mul_le_mul_of_nonneg_left _ hp
      rw [cost, cost, if_pos ht, if_pos hy, ← pow_succ']
      exact pow_le_pow_right₀ ha (((width_spec hy).fix_bit hi).width_le ht)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (cost_nonneg ha _ _ _)

private theorem step_free (ha : 1 ≤ a) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hi : i ∉ P) (hy : y ∈ slice B i false ∩ slice B i true) :
    stepCost p a B i P (update y i b) ≤
      (1-p) * cost a (slice B i false ∪ slice B i true) P y +
      p * cost a (slice B i false ∩ slice B i true) P y := by
  have hu : y ∈ slice B i false ∪ slice B i true := Or.inl hy.1
  have ht : update y i b ∈ B := by
    cases b
    · exact hy.1
    · exact hy.2
  unfold stepCost
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hp'))
    (mul_le_mul_of_nonneg_left ?_ hp)
  · rw [cost, cost, if_pos ht, if_pos hu]
    exact pow_le_pow_right₀ ha (((width_spec hu).erase_bit hi).width_le ht)
  · rw [cost, cost, if_pos ht, if_pos hy]
    exact pow_le_pow_right₀ ha (((width_spec hy).free_bit hi).width_le ht)

/-- The right side is a convex combination with weights (1-p)/2, (1-p)/4,
(1-p)/4, p. When both sections contain the suffix, at most half the union
cost needs to be charged explicitly since each section costs at least as much. -/
private theorem local_bound (ha : 1 ≤ a) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hpa : 2 * p * a ≤ 1 - p) (hi : i ∉ P) (B : Set (V → Bool)) (y : V → Bool) :
    (stepCost p a B i P (update y i false) + stepCost p a B i P (update y i true))/2 ≤
      (1-p)/2 * cost a (slice B i false ∪ slice B i true) P y +
      (1-p)/4 * cost a (slice B i false) P y + (1-p)/4 * cost a (slice B i true) P y +
      p * cost a (slice B i false ∩ slice B i true) P y := by
  have h₀ := mul_nonneg (sub_nonneg.mpr hp') (cost_nonneg ha (slice B i false) P y)
  have h₁ := mul_nonneg (sub_nonneg.mpr hp') (cost_nonneg ha (slice B i true) P y)
  have hM := mul_nonneg (sub_nonneg.mpr hp')
    (cost_nonneg ha (slice B i false ∪ slice B i true) P y)
  have hL := mul_nonneg hp (cost_nonneg ha (slice B i false ∩ slice B i true) P y)
  by_cases hy : y ∈ slice B i false <;> by_cases hz : y ∈ slice B i true
  · have h : y ∈ slice B i false ∩ slice B i true := ⟨hy, hz⟩
    have h₁' := mul_le_mul_of_nonneg_left
      (cost_le (P := P) ha hy (Set.subset_union_left (t := slice B i true))) (sub_nonneg.mpr hp')
    have h₂' := mul_le_mul_of_nonneg_left
      (cost_le (P := P) ha hz (Set.subset_union_right (s := slice B i false))) (sub_nonneg.mpr hp')
    linarith only [h₁', h₂', step_free (b := false) ha hp hp' hi h,
      step_free (b := true) ha hp hp' hi h]
  · rw [step_absent hz]
    linarith only [h₁, hL, step_fix ha hp hp' hpa hi hy]
  · rw [step_absent hy]
    linarith only [h₀, hL, step_fix ha hp hp' hpa hi hz]
  · rw [step_absent hy, step_absent hz]
    linarith only [h₀, h₁, hM, hL]

/-- Probability of a particular mask P ⊆ S for independent inclusion rate p. -/
def weight (p : ℝ) (S P : Finset V) : ℝ :=
  p ^ P.card * (1-p) ^ (S.card - P.card)

omit [DecidableEq V] in
theorem weight_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (S P : Finset V) :
    0 ≤ weight p S P :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

private theorem mask_sum {S : Finset V} (hi : i ∉ S) (p : ℝ) (f : Finset V → ℝ) :
    (∑ P ∈ (insert i S).powerset, weight p (insert i S) P * f P) =
      ∑ P ∈ S.powerset, weight p S P * ((1-p) * f P + p * f (insert i P)) := by
  have hd : Disjoint S.powerset (S.powerset.image (insert i)) := by
    apply disjoint_left.mpr
    intro P hP hP'
    obtain ⟨Q, _, rfl⟩ := mem_image.mp hP'
    exact hi ((mem_powerset.mp hP) (mem_insert_self _ _))
  have hj : Set.InjOn (insert i) (↑S.powerset : Set (Finset V)) := by
    intro A hA B hB
    exact insert_erase_invOn.2.injOn (notMem_mono (mem_powerset.mp hA) hi)
      (notMem_mono (mem_powerset.mp hB) hi)
  rw [powerset_insert, sum_union hd, sum_image hj, ← sum_add_distrib]
  apply sum_congr rfl
  intro P hP
  have hs := mem_powerset.mp hP
  have ht : P.card ≤ S.card := card_le_card hs
  unfold weight
  rw [card_insert_of_notMem hi, card_insert_of_notMem (notMem_mono hs hi),
    Nat.add_sub_add_right, show S.card + 1 - P.card = S.card - P.card + 1 by omega,
    pow_succ, pow_succ]
  ring

variable [Fintype V]

private def flipAt (i : V) : (V → Bool) ≃ (V → Bool) :=
  let f : (V → Bool) → (V → Bool) := fun y => update y i (!y i)
  have h : Function.Involutive f := by
    intro y
    simp [f]
  ⟨f, f, h, h⟩

private theorem split_sum (i : V) (f : (V → Bool) → ℝ) :
    (∑ y, f y) =
      ∑ y : V → Bool, (f (update y i false) + f (update y i true))/2 := by
  calc
    _ = ∑ y, (f y + f (flipAt i y)) / 2 := by
      rw [← sum_div, sum_add_distrib, Equiv.sum_comp]
      ring
    _ = _ := by
      apply sum_congr rfl
      intro y _
      change (f y + f (update y i (!y i))) / 2 = _
      cases h : y i
      · simp [← h]; rw [h]; rfl
      · simp [← h, add_comm]; rw [h]; rfl

/-- The unnormalized sum over uniform tables, averaged over masks. -/
def total (p a : ℝ) (S : Finset V) (B : Set (V → Bool)) : ℝ :=
  ∑ P ∈ S.powerset, weight p S P * ∑ y : V → Bool, cost a B P y

private theorem total_step {S : Finset V} (ha : 1 ≤ a) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hpa : 2 * p * a ≤ 1 - p) (hi : i ∉ S) (B : Set (V → Bool)) :
    total p a (insert i S) B ≤
      (1-p)/2 * total p a S (slice B i false ∪ slice B i true) +
      (1-p)/4 * total p a S (slice B i false) + (1-p)/4 * total p a S (slice B i true) +
      p * total p a S (slice B i false ∩ slice B i true) := by
  unfold total
  rw [mask_sum hi]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro P hP
  have he : i ∉ P := notMem_mono (mem_powerset.mp hP) hi
  have h := sum_le_sum (s := univ) (fun (y : V → Bool) _ => local_bound ha hp hp' hpa he B y)
  rw [← split_sum] at h
  have hh := mul_le_mul_of_nonneg_left h (weight_nonneg hp hp' S P)
  simp only [mul_sum, stepCost, mul_add, mul_left_comm] at hh ⊢
  exact hh

theorem total_le (ha : 1 ≤ a) (hp : 0 ≤ p) (hpa : 2 * p * a ≤ 1 - p)
    (S : Finset V) (B : Set (V → Bool)) :
    total p a S B ≤ Fintype.card (V → Bool) := by
  have hp' : p ≤ 1 := by nlinarith
  induction S using Finset.induction_on generalizing B with
  | empty =>
    simp only [total, powerset_empty, sum_singleton, weight, card_empty, Nat.sub_zero,
      pow_zero, mul_one, one_mul]
    calc
      _ ≤ ∑ _ : V → Bool, (1 : ℝ) := by
        apply sum_le_sum
        intro y _
        by_cases hy : y ∈ B
        · have h : Cert B ∅ y 0 :=
            ⟨∅, Subset.rfl, le_rfl, fun _ _ => ⟨y, hy, by simp⟩⟩
          rw [cost, if_pos hy, Nat.eq_zero_of_le_zero (h.width_le hy), pow_zero]
        · simp [cost, hy]
      _ = _ := by simp
  | @insert i S hi ih =>
    apply (total_step ha hp hp' hpa hi B).trans
    have hM := mul_le_mul_of_nonneg_left (ih (slice B i false ∪ slice B i true))
      (sub_nonneg.mpr hp')
    have h₀ := mul_le_mul_of_nonneg_left (ih (slice B i false)) (sub_nonneg.mpr hp')
    have h₁ := mul_le_mul_of_nonneg_left (ih (slice B i true)) (sub_nonneg.mpr hp')
    have hL := mul_le_mul_of_nonneg_left (ih (slice B i false ∩ slice B i true)) hp
    linarith only [hM, h₀, h₁, hL]

/-- Uniform y and independent mask P with inclusion probability p.
This strengthens Lemma 2 to any p with p(2a+1) ≤ 1. -/
theorem projection_moment (ha : 1 ≤ a) (hp : 0 ≤ p) (hpa : 2 * p * a ≤ 1 - p)
    (B : Set (V → Bool)) :
    (∑ P ∈ (univ : Finset V).powerset, weight p univ P *
      ∑ y : V → Bool, cost a B P y) / Fintype.card (V → Bool) ≤ 1 := by
  have hc : (0 : ℝ) < Fintype.card (V → Bool) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc, one_mul]
  exact total_le ha hp hpa univ B

/-- Lemma 2 at the retention rate used in the manuscript. -/
theorem lemma_two (ha : 1 ≤ a) (B : Set (V → Bool)) :
    total (1 / (4 * (1+a))) a univ B / Fintype.card (V → Bool) ≤ 1 := by
  have h : 0 < 4 * (1+a) := by linarith
  apply projection_moment ha (by positivity)
  field_simp
  linarith

/-- Joint probability of a sampled point in B with no certificate of width r.
The probability is over the full table and the revealed coordinates. -/
def badMass (p : ℝ) (B : Set (V → Bool)) (r : ℕ) : ℝ :=
  (∑ P ∈ (univ : Finset V).powerset, weight p univ P *
    ∑ y : V → Bool, if y ∈ B ∧ ¬Cert B P y r then (1 : ℝ) else 0) /
      Fintype.card (V → Bool)

/-- The tail needed in the erasure graph argument, including the +1 from
integer width. -/
theorem badMass_le (ha : 1 ≤ a) (hp : 0 ≤ p) (hpa : 2 * p * a ≤ 1 - p)
    (B : Set (V → Bool)) (r : ℕ) : badMass p B r ≤ 1 / a^(r+1) := by
  have ha' : 0 < a := by linarith
  have hp' : p ≤ 1 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (projection_moment ha hp hpa B)
  unfold badMass
  rw [div_mul_eq_mul_div, sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro P _
  rw [mul_assoc, sum_mul]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg hp hp' _ _)
  apply sum_le_sum
  intro y _
  split
  next h =>
    have hw : r < width B P y := by
      by_contra! he
      obtain ⟨T, hT, hk, hl⟩ := width_spec (P := P) h.1
      exact h.2 ⟨T, hT, hk.trans he, hl⟩
    rw [one_mul, cost, if_pos h.1]
    exact pow_le_pow_right₀ ha hw
  next => rw [zero_mul]; exact cost_nonneg ha _ _ _

end
end PCAll
