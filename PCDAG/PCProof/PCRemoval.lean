import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# From entropy contraction to erasure graph pruning

This is a finite weighted bipartite graph argument. A greedy saturated packing
costs a factor of two in the cover, avoiding a use of max-flow duality. The
entropy iteration does not need existence of an optimizing coupling.
-/

namespace PCAll.Removal
open Finset Real
open scoped Classical
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- A packing uses only positive-weight edges. -/
structure Packing (μ : X → ℝ) (ν : Y → ℝ) (g : X → Y → ℝ) where
  f : X → Y → ℝ
  nn : ∀ x y, 0 ≤ f x y
  supported : ∀ x y, 0 < f x y → 0 < g x y
  row : ∀ x, ∑ y, f x y ≤ μ x
  col : ∀ y, ∑ x, f x y ≤ ν y

variable {μ : X → ℝ} {ν : Y → ℝ} {g : X → Y → ℝ}

namespace Packing
def mass (C : Packing μ ν g) : ℝ := ∑ x, ∑ y, C.f x y
def entropy (C : Packing μ ν g) : ℝ :=
  ∑ x, ∑ y, C.f x y * log (C.f x y / g x y)

theorem mass_nn (C : Packing μ ν g) : 0 ≤ C.mass :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => C.nn x y

def tight (C : Packing μ ν g) (x : X) (y : Y) : Prop :=
  (∑ z, C.f x z) = μ x ∨ (∑ z, C.f z y) = ν y

private theorem bump (C : Packing μ ν g) (x : X) (y : Y) (hxy : 0 < g x y) :
    ∃ D : Packing μ ν g, D.tight x y ∧ ∀ i j, C.tight i j → D.tight i j := by
  let a := μ x - ∑ j, C.f x j
  let b := ν y - ∑ i, C.f i y
  let d := min a b
  have hd : 0 ≤ d := le_min (sub_nonneg.mpr (C.row x)) (sub_nonneg.mpr (C.col y))
  let F := fun i j => C.f i j + if i = x ∧ j = y then d else 0
  have r (i : X) : (∑ j, F i j) = (∑ j, C.f i j) + if i = x then d else 0 := by
    by_cases h : i = x <;> simp [F, h, sum_add_distrib]
  have c (j : Y) : (∑ i, F i j) = (∑ i, C.f i j) + if j = y then d else 0 := by
    by_cases h : j = y <;> simp [F, h, sum_add_distrib]
  have hrow (i : X) : ∑ j, F i j ≤ μ i := by
    rw [r]
    split
    next h =>
      subst i
      exact (le_sub_iff_add_le'.mp (show d ≤ μ x - ∑ j, C.f x j from min_le_left _ _))
    next => simpa using C.row i
  have hcol (j : Y) : ∑ i, F i j ≤ ν j := by
    rw [c]
    split
    next h =>
      subst j
      exact (le_sub_iff_add_le'.mp (show d ≤ ν y - ∑ i, C.f i y from min_le_right _ _))
    next => simpa using C.col j
  have hf (i : X) (j : Y) : C.f i j ≤ F i j := by
    apply le_add_of_nonneg_right
    split <;> simp [hd]
  refine ⟨⟨F, fun i j => (C.nn i j).trans (hf i j), ?_, hrow, hcol⟩, ?_, ?_⟩
  · intro i j hij
    by_cases h : i = x ∧ j = y
    · exact h.1.symm ▸ h.2.symm ▸ hxy
    · apply C.supported i j
      simpa [F, h] using hij
  · change (∑ j, F x j) = μ x ∨ (∑ i, F i y) = ν y
    rw [r, c, if_pos rfl, if_pos rfl]
    rcases le_total a b with h|h
    · left; rw [show d = a from min_eq_left h]; unfold a; ring
    · right; rw [show d = b from min_eq_right h]; unfold b; ring
  · intro i j hij
    rcases hij with h|h
    · left
      exact le_antisymm (hrow i) (h ▸ sum_le_sum (s := univ) (fun z _ => hf i z))
    · right
      exact le_antisymm (hcol j) (h ▸ sum_le_sum (s := univ) (fun z _ => hf z j))

theorem saturate (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (g : X → Y → ℝ)
    (S : Finset (X × Y)) :
    ∃ C : Packing μ ν g, ∀ e ∈ S, 0 < g e.1 e.2 → C.tight e.1 e.2 := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨⟨fun _ _ => 0, by simp, by simp, by simpa, by simpa⟩, by simp⟩
  | @insert e S _ ih =>
    obtain ⟨C, hC⟩ := ih
    by_cases h : 0 < g e.1 e.2
    · obtain ⟨D, hd, hm⟩ := C.bump _ _ h
      refine ⟨D, fun z hz hg => ?_⟩
      rcases mem_insert.mp hz with rfl | hz
      · exact hd
      · exact hm _ _ (hC z hz hg)
    · refine ⟨C, fun z hz hg => ?_⟩
      rcases mem_insert.mp hz with rfl | hz
      · exact (h hg).elim
      · exact hC z hz hg

/-- For mass α and normalized entropy D, this is α(D + 3 log α). -/
def excess (C : Packing μ ν g) : ℝ :=
  C.entropy + 2 * C.mass * log C.mass

private theorem point_lower {a f u : ℝ} (ha : 0 < a) (hf : 0 ≤ f) (hu : 0 ≤ u)
    (hs : 0 < f → 0 < u) :
    f - u / a^2 ≤ f * log (f/u) + 2*f*log a := by
  rcases hf.eq_or_lt with h|h
  · rw [← h]
    have : 0 ≤ u / a^2 := by positivity
    linarith
  have hp := hs h
  have hl := Real.log_le_sub_one_of_pos (show 0 < u / (f*a^2) by positivity)
  rw [Real.log_div hp.ne' (by positivity), Real.log_mul h.ne' (by positivity),
    Real.log_pow, Nat.cast_ofNat] at hl
  have hm := mul_le_mul_of_nonneg_left hl h.le
  rw [mul_sub, mul_sub, show f * (u / (f*a^2)) = u / a^2 by field_simp] at hm
  rw [Real.log_div h.ne' hp.ne']
  linarith

theorem excess_lower (hg : ∀ x y, 0 ≤ g x y) (C : Packing μ ν g) (h : 0 < C.mass) :
    C.mass - (∑ x, ∑ y, g x y) / C.mass^2 ≤ C.excess := by
  unfold excess entropy
  generalize hm : C.mass = a at *
  have hm' : a = ∑ x, ∑ y, C.f x y := hm.symm
  rw [show 2 * a * log a = (2 * log a) * (∑ x, ∑ y, C.f x y) by rw [←hm']; ring,
    show a - (∑ x, ∑ y, g x y) / a^2 =
      (∑ x, ∑ y, C.f x y) - (∑ x, ∑ y, g x y) / a^2 by rw [← hm']]
  simp only [sum_div, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  linarith only [point_lower h (C.nn x y) (hg x y) (C.supported x y)]

/-- Abstract recoupling hypothesis. The point is to keep the same total mass
and capacities, while contracting just the excess over -3 log α. -/
def Contracts (μ : X → ℝ) (ν : Y → ℝ) (g : X → Y → ℝ) : Prop :=
  ∀ C : Packing μ ν g, 0 < C.mass →
    ∃ D : Packing μ ν g, D.mass = C.mass ∧ D.excess ≤ C.excess / 2

theorem cube_le (hg : ∀ x y, 0 ≤ g x y) (hc : Contracts μ ν g) (C : Packing μ ν g) :
    C.mass ^ 3 ≤ ∑ x, ∑ y, g x y := by
  by_contra! h
  have hm : 0 < C.mass := by
    rcases C.mass_nn.eq_or_lt with he|he
    · have : 0 ≤ ∑ x, ∑ y, g x y := sum_nonneg fun x _ => sum_nonneg fun y _ => hg x y
      rw [← he] at h
      linarith
    exact he
  let A := {r : ℝ | ∃ D : Packing μ ν g, D.mass = C.mass ∧ D.excess = r}
  have hn : A.Nonempty := ⟨C.excess, C, rfl, rfl⟩
  have hl : ∀ r ∈ A, C.mass - (∑ x, ∑ y, g x y) / C.mass^2 ≤ r := by
    rintro r ⟨D,hd,rfl⟩
    have hh := D.excess_lower hg (hd ▸ hm)
    rwa [hd] at hh
  have hb : BddBelow A := ⟨_, hl⟩
  have hp : 0 < sInf A := by
    apply lt_of_lt_of_le _ (le_csInf hn hl)
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    linarith
  have hq : 2 * sInf A ≤ sInf A := by
    apply le_csInf hn
    rintro r ⟨D,hd,rfl⟩
    obtain ⟨E,he,hle⟩ := hc D (hd ▸ hm)
    have hs := csInf_le hb (show E.excess ∈ A from ⟨E,he.trans hd,rfl⟩)
    linarith
  linarith

end Packing

/-- Small exceptional sets meet every positive edge. The factor two comes
from charging the saturated endpoints on both sides of a greedy packing. -/
theorem removal (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hg : ∀ x y, 0 ≤ g x y)
    (hc : Packing.Contracts μ ν g) :
    ∃ L : Finset X, ∃ M : Finset Y, (∀ x y, 0 < g x y → x ∈ L ∨ y ∈ M) ∧
      ((∑ x ∈ L, μ x) + (∑ y ∈ M, ν y))^3 ≤ 8 * ∑ x, ∑ y, g x y := by
  obtain ⟨C, hC⟩ := Packing.saturate hμ hν g univ
  let L := univ.filter fun x => (∑ y, C.f x y) = μ x
  let M := univ.filter fun y => (∑ x, C.f x y) = ν y
  refine ⟨L,M,?_,?_⟩
  · intro x y h
    simpa [L,M,Packing.tight] using hC (x,y) (mem_univ _) h
  have hl : ∑ x ∈ L, μ x ≤ C.mass := by
    rw [sum_congr (s₂ := L) (g := fun x => ∑ y, C.f x y) rfl
      (fun x hx => (mem_filter.mp hx).2.symm)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ L)
      (fun x _ _ => sum_nonneg fun y _ => C.nn x y)
  have hr : ∑ y ∈ M, ν y ≤ C.mass := by
    rw [sum_congr (s₂ := M) (g := fun y => ∑ x, C.f x y) rfl
      (fun y hy => (mem_filter.mp hy).2.symm), Packing.mass, sum_comm (s := univ) (t := univ)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ M)
      (fun y _ _ => sum_nonneg fun x _ => C.nn x y)
  calc
    _ ≤ (2 * C.mass)^3 := pow_le_pow_left₀
      (add_nonneg (sum_nonneg fun x _ => hμ x) (sum_nonneg fun y _ => hν y)) (by linarith) _
    _ = 8 * C.mass^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (C.cube_le hg hc) (by norm_num)

end
end PCAll.Removal
