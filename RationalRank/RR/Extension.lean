import RR.Base
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree

/-!
# Bounded substitution via the multilinear extension

Independently sample each coordinate with its prescribed probability.
The expectation preserves bounds and evaluates exactly at Boolean points.
On a monomial the expectation factors, so substitution multiplies degrees.
-/

namespace RR
open Cslib.BitString Finset

noncomputable section

variable {ι α : Type} [Fintype ι] [DecidableEq ι]
  {d a : ℕ} {U : (ι → Bool) → ℝ}

private def coin (r : ℝ) (b : Bool) : ℝ := if b then r else 1 - r

private def interpolate (p : ι → (α → Bool) → ℝ) :
    ((ι → Bool) → ℝ) →ₗ[ℝ] ((α → Bool) → ℝ) where
  toFun u z := ∑ x, u x * ∏ i, coin (p i z) (x i)
  map_add' u v := by
    ext z
    simp [add_mul, sum_add_distrib]
  map_smul' c u := by
    ext z
    simp [mul_sum, mul_assoc]

private theorem interpolate_monomial (p : ι → (α → Bool) → ℝ) (s : Finset ι) :
    interpolate p (monomial ℝ s) = ∏ i ∈ s, p i := by
  ext z
  let g := fun (i : ι) (b : Bool) =>
    (if i ∈ s then bitVal ℝ b else 1) * coin (p i z) b
  calc
    _ = ∑ x : ι → Bool, ∏ i, g i (x i) := by
      refine sum_congr rfl fun x _ => ?_
      unfold g
      rw [prod_mul_distrib, Fintype.prod_ite_mem s (fun i => bitVal ℝ (x i))]
      rfl
    _ = ∏ i, ∑ b, g i b := (Fintype.prod_sum g).symm
    _ = ∏ i, if i ∈ s then p i z else 1 := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s <;> simp [g, coin, hi]
    _ = _ := by rw [Fintype.prod_ite_mem s (fun i => p i z), Finset.prod_apply]

private theorem interpolate_degree (hu : U ∈ lowDegree ℝ ι d)
    (p : ι → (α → Bool) → ℝ) (hp : ∀ i, p i ∈ lowDegree ℝ α a) :
    interpolate p U ∈ lowDegree ℝ α (d * a) := by
  induction hu using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s, hs, rfl⟩ := hf
    rw [interpolate_monomial]
    exact lowDegree_mono (Nat.mul_le_mul_right a hs) (prod_mem_lowDegree s (fun i _ => hp i))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf => rw [map_smul]; exact Submodule.smul_mem _ c hf

private theorem interpolate_eq (p : ι → (α → Bool) → ℝ) (z : α → Bool) (x : ι → Bool)
    (hx : ∀ i, p i z = bitVal ℝ (x i)) :
    interpolate p U z = U x := by
  change (∑ y, U y * ∏ i, coin (p i z) (y i)) = U x
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · have hw : ∏ i, coin (p i z) (x i) = 1 := by
      apply prod_eq_one
      intro i _
      rw [hx]
      cases x i <;> simp [coin]
    rw [hw, mul_one]
  · intro y _ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    apply mul_eq_zero.mpr
    right
    apply prod_eq_zero (mem_univ i)
    rw [hx]
    cases hy : y i <;> cases hx' : x i <;> simp [hy, hx', coin] at hi ⊢

private theorem interpolate_bound (p : ι → (α → Bool) → ℝ)
    (hb : ∀ i z, p i z ∈ Set.Icc (0 : ℝ) 1)
    (M : ℝ) (hM : ∀ x, |U x| ≤ M) (z : α → Bool) :
    |interpolate p U z| ≤ M := by
  let w := fun x : ι → Bool => ∏ i, coin (p i z) (x i)
  have hw (x) : 0 ≤ w x := by
    apply prod_nonneg
    intro i _
    unfold coin
    split
    · exact (hb i z).1
    · exact sub_nonneg.mpr (hb i z).2
  have hsum : ∑ x, w x = 1 := by
    have h := interpolate_monomial p ∅
    rw [monomial_empty, prod_empty] at h
    simpa [interpolate, w] using congrFun h z
  calc
    _ ≤ ∑ x, |U x * w x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, M * w x := by
      apply sum_le_sum
      intro x _
      rw [abs_mul, abs_of_nonneg (hw x)]
      exact mul_le_mul_of_nonneg_right (hM x) (hw x)
    _ = M := by rw [← mul_sum, hsum, mul_one]

/-- Substituting degree-a functions valued in the unit interval into the
multilinear extension of a degree-d function yields degree at most d*a.
The result agrees at Boolean values and preserves any uniform absolute bound. -/
theorem extend [Fintype α] [DecidableEq α] (hu : U ∈ lowDegree ℝ ι d)
    (p : ι → (α → Bool) → ℝ) (hp : ∀ i, p i ∈ lowDegree ℝ α a)
    (hb : ∀ i z, p i z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ F : (α → Bool) → ℝ, F ∈ lowDegree ℝ α (d * a) ∧
      (∀ z x, (∀ i, p i z = bitVal ℝ (x i)) → F z = U x) ∧
      ∀ M : ℝ, (∀ x, |U x| ≤ M) → ∀ z, |F z| ≤ M := by
  exact ⟨interpolate p U, interpolate_degree hu p hp, interpolate_eq p, interpolate_bound p hb⟩

end
end RR
