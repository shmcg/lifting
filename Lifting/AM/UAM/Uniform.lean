/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.Basic
public import Lifting.AM.UAM

/-! # Unambiguous Disjointness with a uniform public tape -/

public section

namespace Cslib.Communication.Hierarchy.AM

open scoped Classical

variable {R : Type} [Fintype R] [Nonempty R] {n c : ℕ}

/-- Every tape has at most one accepting label on each disjoint pair.
The number of accepting labels on intersecting pairs is unrestricted. -/
theorem disj_unambiguous (hn : 4 ≤ n)
    (A B : R → Fin (2^c) → Word n → Prop)
    (hu : ∀ r x y, disj n x y → ∀ i j,
      A r i x → B r i y → A r j x → B r j y → i = j)
    (hc : ∀ x y, disj n x y → 2/3 ≤ prob (fun r => ∃ i, A r i x ∧ B r i y))
    (hs : ∀ x y, ¬ disj n x y → prob (fun r => ∃ i, A r i x ∧ B r i y) ≤ 1/3) :
    (n : ℝ) ^ (1/4 : ℝ) / 2000000 ≤ (c : ℝ) := by
  have hd {x y : Word n} (h : UAM.apart x y) : disj n x y := by
    intro i hi
    exact Bool.false_ne_true ((h i hi.1).symm.trans hi.2)
  have hp (E : R → Prop) :
      prob E = ∑ r, if E r then (1 : ℝ) / Fintype.card R else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div, prob]
  refine UAM.rectangle_lower_bound (fun _ : R => Fin (2^c))
    (fun r i => {x | A r i x}) (fun r i => {y | B r i y})
    (fun _ => (1 : ℝ) / Fintype.card R) (by simp) (fun _ => by positivity)
    (by simp) (fun r x y h => hu r x y (hd h)) ?_ ?_ hn
  · intro x y h
    convert hc x y (hd h) using 1
    rw [hp]
    apply Finset.sum_congr rfl
    intro r _
    congr
  · intro x y h
    obtain ⟨i, hi, _⟩ := h
    convert hs x y (fun hxy => hxy i hi) using 1
    rw [hp]
    apply Finset.sum_congr rfl
    intro r _
    congr

end Cslib.Communication.Hierarchy.AM
