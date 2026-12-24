module

public import Lifting.Collision.Shrink
import Mathlib.Data.Fintype.Prod

/-! # Partition a subrectangle after the row player announces a common record -/

public section
namespace Collision
open Finset
open scoped Classical BigOperators

/-- The row player sends a global record, then the two players use the partition
from `shrink` for that record. The row sets remember the entire record. -/
theorem menu {X Y I D G : Type} [Fintype X] [Fintype Y] [Fintype D] [Fintype G]
    [DecidableEq X] [DecidableEq Y] [DecidableEq I]
    {k a : ℕ} (hk : 2 ≤ k) (ha : Fintype.card D ≤ 2^a)
    (S : Finset X) (T : Finset Y) (U : X → Finset I) (g : X → G)
    (tag : X → I → D) (idx : D → I) (F : G → D → Y → Prop)
    (hm : ∀ x ∈ S, k ≤ (U x).card)
    (hi : ∀ x ∈ S, ∀ i ∈ U x, idx (tag x i) = i)
    (hd : ∀ x ∈ S, (𝔼 u : Fin k → ↥(U x),
      if Function.Injective (fun j => (u j).val) ∧ ∃ y, ∀ j, F (g x) (tag x (u j).val) y
      then (1 : ℝ) else 0) ≤ ((8*k : ℝ)⁻¹)^k) :
    ∃ (A : Fin (Fintype.card G * 2^(shrinkCost k * (a+1)^2)) → Finset X)
      (B : Fin (Fintype.card G * 2^(shrinkCost k * (a+1)^2)) → Finset Y)
      (V : Fin (Fintype.card G * 2^(shrinkCost k * (a+1)^2)) → X → Finset I),
      (∀ t, A t ⊆ S) ∧ (∀ t, B t ⊆ T) ∧
      (∀ x ∈ S, ∀ y ∈ T, ∃! t, x ∈ A t ∧ y ∈ B t) ∧
      (∀ t, ∀ x ∈ A t, V t x ⊆ U x ∧ 2*k*(V t x).card ≤ (2*k-1)*(U x).card) ∧
      (∀ t, ∃ g0 : G, ∀ x ∈ A t, g x = g0) ∧
      (∀ t, ∀ x ∈ A t, ∀ y ∈ B t, ∀ i ∈ U x, F (g x) (tag x i) y → i ∈ V t x) := by
  let n := 2^(shrinkCost k * (a+1)^2)
  have perRecord (r : G) :=
    shrink hk ha (fun x => x ∈ S ∧ g x = r) U tag idx (F r)
      (fun x h => hm x h.1) (fun x h => hi x h.1)
      (by rintro x ⟨hx,rfl⟩; refine (le_of_eq ?_).trans (hd x hx); apply expect_congr rfl; intros; congr 1)
  choose A B V hp hs hf using perRecord
  let e : Fin (Fintype.card G * n) ≃ G × Fin n :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  have hpart (x : X) (hx : x ∈ S) (y : Y) :
      ∃! t : G × Fin n, A t.1 t.2 x ∧ B t.1 t.2 y := by
    obtain ⟨i,h,h'⟩ := hp (g x) x y ⟨hx,rfl⟩
    refine ⟨(g x,i),h,?_⟩
    rintro ⟨r,j⟩ h''
    have hr : g x = r := (hs r j x h''.1).1.2
    subst r
    exact congrArg (fun z => (g x,z)) (h' j h'')
  refine ⟨(fun t => S.filter (A (e t).1 (e t).2)),
    (fun t => T.filter (B (e t).1 (e t).2)),
    (fun t => V (e t).1 (e t).2),
    fun _ => filter_subset _ _, fun _ => filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨p,hp',hu⟩ := hpart x hx y
    simp only [mem_filter, hx, hy, true_and]
    refine ⟨e.symm p, ?_, ?_⟩
    · dsimp only
      rw [e.apply_symm_apply]
      exact hp'
    · intro j hj
      exact e.injective ((hu (e j) hj).trans (e.apply_symm_apply p).symm)
  · intro t x hx
    exact (hs _ _ _ (mem_filter.mp hx).2).2
  · intro t
    exact ⟨(e t).1,fun x hx => (hs _ _ _ (mem_filter.mp hx).2).1.2⟩
  · intro t x hx y hy i hi' h
    have hr : g x = (e t).1 := (hs _ _ _ (mem_filter.mp hx).2).1.2
    rw [hr] at h
    exact hf _ _ _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2 i hi' h

end Collision
