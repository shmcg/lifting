module

public import Lifting.Triangle.Round
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-! # Reserving representatives for blocks of comparisons

Vertices are processed in increasing order. At a vertex we record the whole
weak upper tail of its score on the live set, then remove only the strict
upper tail. Every recorded representative respects all earlier thresholds.
-/

namespace TriangleLift
open Finset

/-- Each vertex reserves at least a `2⁻ᵏ` fraction of the original set.
Every point in that reserve witnesses the vertex's threshold from above
and every earlier threshold from below. Constant scores are preserved. -/
theorem reserve {X : Type} [DecidableEq X] {s k : ℕ} (a : Fin s → X → ℝ)
    (S : Finset X) (hs : s ≤ 2^k) (hS : S.Nonempty) :
    ∃ (A : Fin s → ℝ) (E : Fin s → Finset X), ∀ v,
      E v ⊆ S ∧ S.card ≤ (E v).card * 2^k ∧
      (∀ x ∈ E v, A v ≤ a v x) ∧
      (∀ w, w < v → ∀ x ∈ E v, a w x ≤ A w) ∧
      (∀ r : ℝ, (∀ x, a v x = r) → A v = r) := by
  suffices aux : ∀ I : Finset (Fin s),
      ∃ (A : Fin s → ℝ) (E : Fin s → Finset X) (L : Finset X),
        L ⊆ S ∧ S.card * 2^k ≤ L.card * 2^k + I.card * S.card ∧
        (∀ v ∈ I, ∀ x ∈ L, a v x ≤ A v) ∧
        (∀ v ∈ I, E v ⊆ S ∧ S.card ≤ (E v).card * 2^k ∧
          (∀ x ∈ E v, A v ≤ a v x) ∧
          (∀ w ∈ I, w < v → ∀ x ∈ E v, a w x ≤ A w) ∧
          (∀ r : ℝ, (∀ x, a v x = r) → A v = r)) by
    obtain ⟨A,E,_,_,_,_,h⟩ := aux univ
    refine ⟨A,E,fun v => ?_⟩
    obtain ⟨hsub,hcard,hl,hu,hc⟩ := h v (mem_univ _)
    exact ⟨hsub,hcard,hl,fun w => hu w (mem_univ _),hc⟩
  intro I
  induction I using Finset.induction_on_max with
  | empty =>
    refine ⟨fun _ => 0, fun _ => ∅, S, ?_⟩
    simp
  | insert v I hlt ih =>
    obtain ⟨A,E,L,hsub,hmass,hlive,hprev⟩ := ih
    have hv : v ∉ I := fun h => (hlt v h).false
    have hbudget := (insert v I).card_le_univ
    rw [card_insert_of_notMem hv, Fintype.card_fin] at hbudget
    have hcount := Nat.mul_le_mul_right S.card (hbudget.trans hs)
    rw [Nat.succ_mul, Nat.mul_comm (2^k)] at hcount
    have hL : S.card ≤ L.card * 2^k := by omega
    -- Scaling every point by 2^k lets us take the original cardinality
    -- as the quantile threshold, including when it is not divisible by 2^k.
    obtain ⟨x,_,hkeep,hdrop⟩ := quantile (fun _ => ((2^k : ℕ) : ℝ)) (a v)
      (fun _ => Nat.cast_nonneg _) L (Nat.cast_pos.mpr (card_pos.mpr hS)) (by
        rw [sum_const,nsmul_eq_mul]
        exact_mod_cast hL)
    let T := L.filter fun y => a v x ≤ a v y
    let D := L.filter fun y => a v x < a v y
    rw [sum_const,nsmul_eq_mul] at hkeep hdrop
    have hT : S.card ≤ T.card * 2^k := by exact_mod_cast hkeep
    have hD : D.card * 2^k < S.card := by exact_mod_cast hdrop
    let A' := Function.update A v (a v x)
    let E' := Function.update E v T
    have hAv : A' v = a v x := Function.update_self _ _ _
    have hEv : E' v = T := Function.update_self _ _ _
    have hAw (w) (hw : w ∈ I) : A' w = A w := Function.update_of_ne (hlt w hw).ne _ _
    have hEw (w) (hw : w ∈ I) : E' w = E w := Function.update_of_ne (hlt w hw).ne _ _
    refine ⟨A',E',L \ D,sdiff_subset.trans hsub,?_,?_,?_⟩
    · have hpart := congrArg (· * 2^k) (card_sdiff_add_card_eq_card
        (show D ⊆ L from filter_subset _ _))
      rw [Nat.add_mul] at hpart
      rw [card_insert_of_notMem hv, Nat.succ_mul]
      omega
    · intro w hw y hy
      obtain ⟨hyL,hyD⟩ := mem_sdiff.mp hy
      rcases mem_insert.mp hw with rfl | hw
      · rw [hAv]
        exact le_of_not_gt fun h => hyD (mem_filter.mpr ⟨hyL,h⟩)
      · rw [hAw w hw]
        exact hlive w hw y hyL
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · rw [hAv,hEv]
        refine ⟨(filter_subset _ _).trans hsub,hT,
          fun y hy => (mem_filter.mp hy).2,?_,fun r hr => hr x⟩
        intro u hu huv y hy
        have huI := (mem_insert.mp hu).resolve_left huv.ne
        rw [hAw u huI]
        exact hlive u huI y (mem_filter.mp hy).1
      · rw [hAw w hw,hEw w hw]
        obtain ⟨he,hc,hl,hu,hr⟩ := hprev w hw
        refine ⟨he,hc,hl,?_,hr⟩
        intro u hmem huw
        have huI := (mem_insert.mp hmem).resolve_left (huw.trans (hlt w hw)).ne
        rw [hAw u huI]
        exact hu u huI huw

end TriangleLift
