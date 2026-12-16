/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.Bounded.Lower

/-! # Reducing perfect completeness to the two-sided guarantee -/

public section

namespace UAM.Bounded

/-- With probability one third, reject independently of the input. On
the remaining tapes keep all original rectangles. This converts the
guarantees 1 and 1/2 to 2/3 and 1/3 at the same cost and multiplicity. -/
theorem thin {n c k : ℕ} {Ω : Type} [Fintype Ω]
    (C : Ω → Family n c k) (μ : Ω → ℝ)
    (hn : ∀ r, 0 ≤ μ r) (hm : ∑ r, μ r = 1)
    (hy : ∀ x y, apart x y → 1 ≤ ∑ r, μ r * hit (C r) x y)
    (hs : ∀ x y, oneCommon x y → (∑ r, μ r * hit (C r) x y) ≤ 1/2) :
    Nonempty (Protocol n c k (Option Ω)) := by
  let reject : Family n c k := {
    A := fun _ _ => false
    B := fun _ _ => false
    bound := by simp
  }
  let cover : Option Ω → Family n c k := fun r => r.elim reject C
  let weight : Option Ω → ℝ := fun r => r.elim (1/3) (fun s => (2/3) * μ s)
  have acceptance (x y : W n) :
      (∑ r, weight r * hit (cover r) x y) = 2/3 * ∑ r, μ r * hit (C r) x y := by
    have he : hit reject x y = 0 := by simp [hit, Found, reject]
    rw [Fintype.sum_option, Finset.mul_sum]
    simp [cover, weight, he, mul_assoc]
  refine ⟨cover, weight, ?_, ?_, ?_, ?_⟩
  · intro r
    cases r with
    | none => norm_num [weight]
    | some r => exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2/3) (hn r)
  · rw [Fintype.sum_option]
    change (1:ℝ)/3 + ∑ r, 2/3 * μ r = 1
    rw [← Finset.mul_sum, hm]
    norm_num
  · intro x y h
    rw [acceptance]
    linarith only [hy x y h]
  · intro x y h
    rw [acceptance]
    linarith only [hs x y h]

end UAM.Bounded
