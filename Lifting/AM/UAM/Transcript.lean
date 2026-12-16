/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Tree
public import Lifting.AM.UAM.Path

/-! A transcript factors across players even when each player privately
updates the history-dependent kernel using their own split. Adding local
checks as transcript flags does not change triangular discrimination. -/

@[expose] public section

namespace UAM
noncomputable section
variable {c : ℕ}

def prodK (L R : List (Pair c) → Lab c → ℝ) (h : List (Pair c)) (ij : Pair c) : ℝ :=
  L h ij.1 * R h ij.2

theorem prodK_sum (L R : List (Pair c) → Lab c → ℝ)
    (hL : ∀ h, ∑ i, L h i = 1) (hR : ∀ h, ∑ j, R h j = 1)
    (h : List (Pair c)) : ∑ ij, prodK L R h ij = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [prodK, ← Finset.mul_sum, hR, mul_one, hL]

theorem prodK_nonneg (L R : List (Pair c) → Lab c → ℝ)
    (hL : ∀ h i, 0 ≤ L h i) (hR : ∀ h j, 0 ≤ R h j)
    (h : List (Pair c)) (ij : Pair c) : 0 ≤ prodK L R h ij :=
  mul_nonneg (hL _ _) (hR _ _)

theorem run_prodK (L R : List (Pair c) → Lab c → ℝ)
    (h : List (Pair c)) (r : ℕ) (z : Fin r → Pair c) :
    run (prodK L R) h r z =
      run (fun h ij => L h ij.1) h r z * run (fun h ij => R h ij.2) h r z := by
  induction r generalizing h with
  | zero => simp [run]
  | succ r ih =>
    rw [run, run, run, ih]
    unfold prodK
    ring

def left (L : List (Pair c) → Lab c → ℝ) (A : Lab c → Bool) (ω : Out c) : ℝ :=
  if ω.2.1 = aliceFlags A ω.1
  then run (fun h (ij : Pair c) => L h ij.1) [] (rounds c) ω.1 else 0

def right (R : List (Pair c) → Lab c → ℝ) (B : Lab c → Bool) (ω : Out c) : ℝ :=
  if ω.2.2 = bobFlags B ω.1
  then run (fun h (ij : Pair c) => R h ij.2) [] (rounds c) ω.1 else 0

def prob (L R : List (Pair c) → Lab c → ℝ) (A B : Lab c → Bool) (ω : Out c) : ℝ :=
  left L A ω * right R B ω

theorem left_nonneg (L : List (Pair c) → Lab c → ℝ)
    (A : Lab c → Bool) (hL : ∀ h i, 0 ≤ L h i) (ω : Out c) :
    0 ≤ left L A ω := by
  unfold left
  split
  · exact run_nonneg _ (fun h ij => hL h ij.1) _ _ _
  · exact le_rfl

theorem right_nonneg (R : List (Pair c) → Lab c → ℝ)
    (B : Lab c → Bool) (hR : ∀ h j, 0 ≤ R h j) (ω : Out c) :
    0 ≤ right R B ω := by
  unfold right
  split
  · exact run_nonneg _ (fun h ij => hR h ij.2) _ _ _
  · exact le_rfl

theorem prob_nonneg (L R : List (Pair c) → Lab c → ℝ)
    (A B : Lab c → Bool) (hL : ∀ h i, 0 ≤ L h i) (hR : ∀ h j, 0 ≤ R h j) (ω : Out c) :
    0 ≤ prob L R A B ω := mul_nonneg (left_nonneg L A hL ω) (right_nonneg R B hR ω)

theorem prob_eq (L R : List (Pair c) → Lab c → ℝ)
    (A B : Lab c → Bool) (ω : Out c) :
    prob L R A B ω = if ω.2 = (aliceFlags A ω.1, bobFlags B ω.1)
      then run (prodK L R) [] (rounds c) ω.1 else 0 := by
  unfold prob left right
  rcases ω with ⟨z, f, g⟩
  by_cases h : f = aliceFlags A z <;> by_cases h' : g = bobFlags B z <;>
    simp [h, h', run_prodK]

theorem prob_sum (L R : List (Pair c) → Lab c → ℝ)
    (A B : Lab c → Bool) (hL : ∀ h, ∑ i, L h i = 1) (hR : ∀ h, ∑ j, R h j = 1) :
    ∑ ω, prob L R A B ω = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [prob_eq]
  simpa using (run_sum _ (prodK_sum L R hL hR) [] (rounds c))

theorem prob_accept (L R : List (Pair c) → Lab c → ℝ) (A B : Lab c → Bool) :
    (∑ ω, if event ω then prob L R A B ω else 0) =
      ∑ z, if passed A B z then run (prodK L R) [] (rounds c) z else 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single (aliceFlags A z, bobFlags B z)]
  · by_cases e : event (z, aliceFlags A z, bobFlags B z) = true <;> simp [prob_eq, passed, e]
  · intro f _ hf
    simp [prob_eq, hf]
  · simp

theorem prob_tri (L R L' R' : List (Pair c) → Lab c → ℝ) (A B : Lab c → Bool) :
    (∑ ω, tri (prob L R A B ω) (prob L' R' A B ω)) =
      ∑ z, tri (run (prodK L R) [] (rounds c) z) (run (prodK L' R') [] (rounds c) z) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single (aliceFlags A z, bobFlags B z)]
  · simp [prob_eq]
  · intro f _ hf
    simp [prob_eq, hf, tri]
  · simp

end
end UAM
