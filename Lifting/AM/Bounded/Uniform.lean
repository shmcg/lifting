/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.Basic
public import Lifting.AM.Bounded.Main

/-! # Bounded multiplicity for Disjointness with uniform public randomness -/

public section

namespace Cslib.Communication.Hierarchy.AM

open scoped Classical

variable {R : Type} [Fintype R] [Nonempty R] {n c k : ℕ}

/-- A uniform public-tape protocol with pointwise soundness induces a
weighted protocol on the unique-intersection promise. The construction
retains every individual label, including duplicate rectangles. -/
theorem uniform_protocol
    (A B : R → Fin (2^c) → Word n → Prop)
    (hm : ∀ r x y, disj n x y →
      (Finset.univ.filter (fun i => A r i x ∧ B r i y)).card ≤ k)
    (hc : ∀ x y, disj n x y → 2/3 ≤ prob (fun r => ∃ i, A r i x ∧ B r i y))
    (hs : ∀ x y, ¬ disj n x y → prob (fun r => ∃ i, A r i x ∧ B r i y) ≤ 1/3) :
    Nonempty (UAM.Bounded.Protocol n c k R) := by
  have hd {x y : Word n} (h : UAM.apart x y) : disj n x y := by
    intro i hi
    exact Bool.false_ne_true ((h i hi.1).symm.trans hi.2)
  let C : R → UAM.Bounded.Family n c k := fun r => {
    A := fun x i => decide (A r i x)
    B := fun y i => decide (B r i y)
    bound := by
      intro x y h
      convert hm r x y (hd h) using 2
      congr 1
      ext i
      simp
  }
  have hp (x y : Word n) :
      (∑ r, (1:ℝ) / Fintype.card R * UAM.Bounded.hit (C r) x y) =
        prob (fun r => ∃ i, A r i x ∧ B r i y) := by
    have hu (E : R → Prop) :
        prob E = ∑ r, if E r then (1:ℝ) / Fintype.card R else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div, prob]
    rw [hu]
    apply Finset.sum_congr rfl
    intro r _
    simp [UAM.Bounded.hit, UAM.Bounded.Found, C, mul_ite]
  refine ⟨C, fun _ => (1:ℝ) / Fintype.card R, fun _ => by positivity, by simp, ?_, ?_⟩
  · intro x y h
    exact (hc x y (hd h)).trans (hp x y).ge
  · intro x y h
    obtain ⟨i, hi, _⟩ := h
    exact (hp x y).le.trans (hs x y (fun hxy => hxy i hi))

/-- A fixed upper bound on the number of accepting labels per disjoint
input and tape gives a fourth-root communication lower bound. -/
theorem disj_bounded_multiplicity (hk : 1 ≤ k)
    (A B : R → Fin (2^c) → Word n → Prop)
    (hm : ∀ r x y, disj n x y →
      (Finset.univ.filter (fun i => A r i x ∧ B r i y)).card ≤ k)
    (hc : ∀ x y, disj n x y → 2/3 ≤ prob (fun r => ∃ i, A r i x ∧ B r i y))
    (hs : ∀ x y, ¬ disj n x y → prob (fun r => ∃ i, A r i x ∧ B r i y) ≤ 1/3) :
    n ≤ 10^35 * (c+1)^4 * k^10 := by
  obtain ⟨P⟩ := uniform_protocol A B hm hc hs
  exact UAM.Bounded.lower_bound hk P

end Cslib.Communication.Hierarchy.AM
