module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Simultaneous rounding for a triangle DAG

Index vertices in an order with children before parents. We maintain original
weights on the live representatives. Each vertex is charged once, including a
vertex shared by many paths. All finsets and sums here are over the original
sample spaces, so conditioning on survival is unnecessary.
-/

open Finset
namespace TriangleLift

variable {X : Type*}

/-- Weighted upper quantile on a nonempty live set. Repeated scores are allowed. -/
theorem quantile (p a : X → ℝ) (hp : ∀ x, 0 ≤ p x) (S : Finset X)
    {t : ℝ} (ht : 0 < t) (hS : t ≤ ∑ x ∈ S, p x) :
    ∃ x ∈ S, t ≤ ∑ y ∈ S with a x ≤ a y, p y ∧
      (∑ y ∈ S with a x < a y, p y) < t := by
  have hne : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hS
    exact ht.not_ge hS
  obtain ⟨u, hu, hmin⟩ := exists_min_image S a hne
  let T := S.filter (fun x => t ≤ ∑ y ∈ S with a x ≤ a y, p y)
  have huT : u ∈ T := by
    refine mem_filter.mpr ⟨hu, hS.trans ?_⟩
    exact sum_le_sum_of_subset_of_nonneg
      (fun y hy => mem_filter.mpr ⟨hy, hmin y hy⟩) (fun y _ _ => hp y)
  obtain ⟨x, hx, hmax⟩ := exists_max_image T a ⟨u, huT⟩
  refine ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2, ?_⟩
  by_contra! hn
  let U := S.filter (fun y => a x < a y)
  have hU : U.Nonempty := by
    by_contra he
    change t ≤ ∑ y ∈ U, p y at hn
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hn
    exact ht.not_ge hn
  obtain ⟨v, hv, hvmin⟩ := exists_min_image U a hU
  obtain ⟨hvS, hxv⟩ := mem_filter.mp hv
  apply hxv.not_ge (hmax v _)
  refine mem_filter.mpr ⟨hvS, hn.trans ?_⟩
  exact sum_le_sum_of_subset_of_nonneg
    (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, hvmin y hy⟩) (fun y _ _ => hp y)

variable [Fintype X]

/-- When the quantile witness is x, the loss consists of its strict upper
tail and the part of its bucket strictly above the public level. -/
theorem round_step (p a level : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hl : ∀ x, level x ≤ a x) {m : ℝ}
    (hm : ∀ x, (∑ y with level x < a y ∧ a y ≤ a x, p y) ≤ m)
    (S : Finset X) {t : ℝ} (ht : 0 < t) (hS : t ≤ ∑ x ∈ S, p x) :
    ∃ x ∈ S, t ≤ ∑ y with level x ≤ a y, p y ∧
      (∑ y ∈ S, p y) ≤ (∑ y ∈ S with a y ≤ level x, p y) + (t + m) := by
  obtain ⟨x, hx, hq, hu⟩ := quantile p a hp S ht hS
  refine ⟨x, hx, hq.trans ?_, ?_⟩
  · exact sum_le_sum_of_subset_of_nonneg
      (fun y hy => mem_filter.mpr ⟨mem_univ _, (hl x).trans (mem_filter.mp hy).2⟩)
      (fun y _ _ => hp y)
  let U := S.filter (fun y => ¬ a y ≤ level x)
  have hpart := sum_filter_add_sum_filter_not U (fun y => a x < a y) p
  have hhigh : (∑ y ∈ U with a x < a y, p y) ≤ t := by
    refine le_trans ?_ hu.le
    exact sum_le_sum_of_subset_of_nonneg
      (fun y hy => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1, (mem_filter.mp hy).2⟩)
      (fun y _ _ => hp y)
  have hlow : (∑ y ∈ U with ¬ a x < a y, p y) ≤ m := by
    refine le_trans ?_ (hm x)
    apply sum_le_sum_of_subset_of_nonneg _ (fun y _ _ => hp y)
    intro y hy
    obtain ⟨hyU, hyx⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_univ _, lt_of_not_ge (mem_filter.mp hyU).2, le_of_not_gt hyx⟩
  have h := add_le_add hhigh hlow
  rw [hpart] at h
  exact (sum_filter_add_sum_filter_not S (fun y => a y ≤ level x) p).symm.le.trans
    (add_le_add le_rfl h)

variable {s : ℕ}

/-- Simultaneous one-sided rounding. Each threshold has a witness satisfying *all*
previous constraints, and captures the required mass in the original distribution. -/
theorem round_side (p : X → ℝ) (a level : Fin s → X → ℝ) (t m : Fin s → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hl : ∀ i x, level i x ≤ a i x)
    (hm : ∀ i x, (∑ y with level i x < a i y ∧ a i y ≤ a i x, p y) ≤ m i)
    (hm0 : ∀ i, 0 ≤ m i) (ht : ∀ i, 0 < t i)
    (hbudget : ∑ i, (t i + m i) ≤ 1) :
    ∃ A : Fin s → ℝ, ∀ i,
      (∃ x, A i = level i x ∧ ∀ j, j < i → a j x ≤ A j) ∧
      t i ≤ ∑ y with A i ≤ a i y, p y := by
  suffices aux : ∀ I : Finset (Fin s), ∃ (A : Fin s → ℝ) (S : Finset X),
      1 ≤ (∑ y ∈ S, p y) + ∑ i ∈ I, (t i + m i) ∧
      (∀ y ∈ S, ∀ j ∈ I, a j y ≤ A j) ∧
      (∀ i ∈ I, (∃ x, A i = level i x ∧ ∀ j ∈ I, j < i → a j x ≤ A j) ∧
        t i ≤ ∑ y with A i ≤ a i y, p y) by
    obtain ⟨A, _, _, _, h⟩ := aux univ
    refine ⟨A, fun i => ?_⟩
    obtain ⟨⟨x, hx, hj⟩, hq⟩ := h i (mem_univ _)
    exact ⟨⟨x, hx, fun j => hj j (mem_univ _)⟩, hq⟩
  intro I
  induction I using Finset.induction_on_max with
  | empty =>
    refine ⟨fun _ => 0, univ, ?_⟩
    simp [hp1]
  | insert i I hlt ih =>
    obtain ⟨A, S, hmass, hlive, hw⟩ := ih
    have hi : i ∉ I := fun h => (hlt i h).false
    have hiBudget : (∑ j ∈ insert i I, (t j + m j)) ≤ 1 :=
      le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun j _ _ => add_nonneg (ht j).le (hm0 j))) hbudget
    rw [sum_insert hi] at hiBudget
    have hS : t i ≤ ∑ y ∈ S, p y := by linarith only [hiBudget, hmass, hm0 i]
    obtain ⟨x, hx, hq, hc⟩ := round_step p (a i) (level i) hp (hl i) (hm i) S (ht i) hS
    let A' := Function.update A i (level i x)
    have hAi : A' i = level i x := Function.update_self _ _ _
    have hAj (j : Fin s) (hj : j ∈ I) : A' j = A j :=
      Function.update_of_ne (hlt j hj).ne _ _
    refine ⟨A', S.filter (fun y => a i y ≤ level i x), ?_, ?_, ?_⟩
    · rw [sum_insert hi]
      linarith only [hmass, hc]
    · intro y hy j hj
      obtain ⟨hyS, hyi⟩ := mem_filter.mp hy
      rcases mem_insert.mp hj with rfl | hj
      · exact hyi.trans hAi.ge
      · exact (hlive y hyS j hj).trans (hAj j hj).ge
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · refine ⟨⟨x, hAi, ?_⟩, by rwa [hAi]⟩
        intro k hk hklt
        have hkI := (mem_insert.mp hk).resolve_left hklt.ne
        exact (hlive x hx k hkI).trans (hAj k hkI).ge
      · obtain ⟨⟨y, hy, hyj⟩, hyq⟩ := hw j hj
        rw [hAj j hj]
        refine ⟨⟨y, hy, ?_⟩, hyq⟩
        intro k hk hklt
        have hkI := (mem_insert.mp hk).resolve_left (hklt.trans (hlt j hj)).ne
        exact (hyj k hkI hklt).trans (hAj k hkI).ge

variable {Y Z W : Type*} [Fintype Y]

/-- Each child cover persists after rounding, even at shared children.
The input-dependent distributions on the two sides need not be uniform. -/
theorem round_dag (a : Fin s → X → ℝ) (b : Fin s → Y → ℝ)
    (r : Fin s) (hb : ∀ y, b r y = 0)
    (L : Fin s → Finset ℝ) (level : Fin s → X → ℝ)
    (hL : ∀ i x, level i x ∈ L i) (hl : ∀ i x, level i x ≤ a i x)
    (hlr : ∀ x, level r x = 0)
    (P : Z → X → ℝ) (Q : W → Y → ℝ)
    (hp : ∀ z x, 0 ≤ P z x) (hp1 : ∀ z, ∑ x, P z x = 1)
    (hq : ∀ w y, 0 ≤ Q w y) (hq1 : ∀ w, ∑ y, Q w y = 1)
    (α m : Fin s → Z → ℝ) (β : Fin s → W → ℝ)
    (hα : ∀ i z, 0 < α i z) (hβ : ∀ i w, 0 < β i w)
    (hm0 : ∀ i z, 0 ≤ m i z)
    (hm : ∀ i z x, (∑ y with level i x < a i y ∧ a i y ≤ a i x, P z y) ≤ m i z)
    (hrow : ∀ z, ∑ i, (α i z + m i z) ≤ 1)
    (hcol : ∀ w, ∑ i, β i w ≤ 1) :
    ∃ (A : Fin s → Z → ℝ) (B : Fin s → W → ℝ),
      (∀ i z, A i z ∈ L i) ∧ (∀ z, A r z = 0) ∧ (∀ w, B r w = 0) ∧
      (∀ i j k, j < i → k < i →
        (∀ x y, b i y ≤ a i x → b j y ≤ a j x ∨ b k y ≤ a k x) →
        ∀ z w, B i w ≤ A i z → B j w ≤ A j z ∨ B k w ≤ A k z) ∧
      (∀ i z, α i z ≤ ∑ x with A i z ≤ a i x, P z x) ∧
      (∀ i w, β i w ≤ ∑ y with b i y ≤ B i w, Q w y) := by
  classical
  have row (z : Z) := round_side (P z) a level (fun i => α i z) (fun i => m i z)
    (hp z) (hp1 z) hl (fun i => hm i z) (fun i => hm0 i z) (fun i => hα i z) (hrow z)
  have col (w : W) := round_side (Q w) (fun i y => -b i y) (fun i y => -b i y)
    (fun i => β i w) (fun _ => 0) (hq w) (hq1 w) (fun _ _ => le_rfl)
    (by
      intro i y
      have h : ∀ y', ¬ (-b i y < -b i y' ∧ -b i y' ≤ -b i y) :=
        fun _ h => h.1.not_ge h.2
      simp only [h, filter_false, sum_empty, le_refl])
    (fun _ => le_rfl) (fun i => hβ i w) (by simpa using hcol w)
  let A : Fin s → Z → ℝ := fun i z => (row z).choose i
  let B : Fin s → W → ℝ := fun i w => -(col w).choose i
  have hA (z : Z) (i : Fin s) :
      ∃ x, A i z = level i x ∧ ∀ j, j < i → a j x ≤ A j z :=
    ((row z).choose_spec i).1
  have hB (w : W) (i : Fin s) :
      ∃ y, B i w = b i y ∧ ∀ j, j < i → B j w ≤ b j y := by
    obtain ⟨y, hy, hj⟩ := ((col w).choose_spec i).1
    exact ⟨y, by simp only [B, hy, neg_neg], fun j h => neg_le.mp (hj j h)⟩
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i z
    obtain ⟨x, hx, _⟩ := hA z i
    exact hx.symm ▸ hL i x
  · intro z
    obtain ⟨x, hx, _⟩ := hA z r
    exact hx.trans (hlr x)
  · intro w
    obtain ⟨y, hy, _⟩ := hB w r
    exact hy.trans (hb y)
  · intro i j k hj hk hcov z w hi
    obtain ⟨x, hx, hx'⟩ := hA z i
    obtain ⟨y, hy, hy'⟩ := hB w i
    have hxy : b i y ≤ a i x := hy.ge.trans (hi.trans (hx.le.trans (hl i x)))
    exact (hcov x y hxy).imp
      (fun h => (hy' j hj).trans (h.trans (hx' j hj)))
      (fun h => (hy' k hk).trans (h.trans (hx' k hk)))
  · exact fun i z => ((row z).choose_spec i).2
  · intro i w
    simpa only [B, le_neg] using ((col w).choose_spec i).2

open scoped Classical in
private noncomputable def weight (S : Finset X) (x : X) : ℝ :=
  if x ∈ S then (S.card : ℝ)⁻¹ else 0

omit [Fintype X] in
private theorem weight_nonneg (S : Finset X) (x : X) : 0 ≤ weight S x := by
  unfold weight
  split
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

private theorem weight_sum (S : Finset X) (p : X → Prop) [DecidablePred p] :
    (∑ x with p x, weight S x) = ((S.filter p).card : ℝ) / (S.card : ℝ) := by
  classical
  have he : ((univ.filter p).filter fun x => x ∈ S) = S.filter p := by
    ext
    simp [and_comm]
  unfold weight
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, div_eq_mul_inv]

omit [Fintype X] in
private theorem cast_pos (S : Finset X) (hS : S.Nonempty) : 0 < (S.card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr hS)

private theorem weight_total (S : Finset X) (hS : S.Nonempty) : ∑ x, weight S x = 1 := by
  simpa [div_self (cast_pos S hS).ne'] using weight_sum S (fun _ => True)

/-- For uniform distributions on nonempty sets of representatives, the
hypotheses and conclusions can equivalently be expressed by counting. -/
theorem round_uniform (a : Fin s → X → ℝ) (b : Fin s → Y → ℝ)
    (r : Fin s) (hb : ∀ y, b r y = 0)
    (L : Fin s → Finset ℝ) (level : Fin s → X → ℝ)
    (hL : ∀ i x, level i x ∈ L i) (hl : ∀ i x, level i x ≤ a i x)
    (hlr : ∀ x, level r x = 0)
    (S : Z → Finset X) (V : W → Finset Y)
    (hS : ∀ z, (S z).Nonempty) (hV : ∀ w, (V w).Nonempty)
    (α m : Fin s → Z → ℝ) (β : Fin s → W → ℝ)
    (hα : ∀ i z, 0 < α i z) (hβ : ∀ i w, 0 < β i w)
    (hm0 : ∀ i z, 0 ≤ m i z)
    (hm : ∀ i z x, (((S z).filter fun y => level i x < a i y ∧ a i y ≤ a i x).card : ℝ)
      ≤ m i z * (S z).card)
    (hrow : ∀ z, ∑ i, (α i z + m i z) ≤ 1)
    (hcol : ∀ w, ∑ i, β i w ≤ 1) :
    ∃ (A : Fin s → Z → ℝ) (B : Fin s → W → ℝ),
      (∀ i z, A i z ∈ L i) ∧ (∀ z, A r z = 0) ∧ (∀ w, B r w = 0) ∧
      (∀ i j k, j < i → k < i →
        (∀ x y, b i y ≤ a i x → b j y ≤ a j x ∨ b k y ≤ a k x) →
        ∀ z w, B i w ≤ A i z → B j w ≤ A j z ∨ B k w ≤ A k z) ∧
      (∀ i z, α i z * (S z).card ≤ (((S z).filter fun x => A i z ≤ a i x).card : ℝ)) ∧
      (∀ i w, β i w * (V w).card ≤ (((V w).filter fun y => b i y ≤ B i w).card : ℝ)) := by
  have hm' (i : Fin s) (z : Z) (x : X) :
      (∑ y with level i x < a i y ∧ a i y ≤ a i x, weight (S z) y) ≤ m i z := by
    rw [weight_sum]
    exact (div_le_iff₀ (cast_pos _ (hS z))).mpr (hm i z x)
  obtain ⟨A, B, hL', ha', hb', hc, haq, hbq⟩ :=
    round_dag a b r hb L level hL hl hlr (fun z => weight (S z)) (fun w => weight (V w))
      (fun _ => weight_nonneg _) (fun z => weight_total _ (hS z))
      (fun _ => weight_nonneg _) (fun w => weight_total _ (hV w))
      α m β hα hβ hm0 hm' hrow hcol
  refine ⟨A, B, hL', ha', hb', hc, ?_, ?_⟩
  · intro i z
    have h := haq i z
    rw [weight_sum] at h
    exact (le_div_iff₀ (cast_pos _ (hS z))).mp h
  · intro i w
    have h := hbq i w
    rw [weight_sum] at h
    exact (le_div_iff₀ (cast_pos _ (hV w))).mp h

end TriangleLift
