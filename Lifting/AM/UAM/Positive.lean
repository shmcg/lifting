/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Problem

@[expose] public section

namespace UAM

variable {n c : ℕ} {Ω : Type} [Fintype Ω]

/-- With one rectangle, two accepted diagonal entries force both cross entries. -/
private lemma cross_hit (C : Cover n 0) (x y x' y' : W n) :
    hit C x y * hit C x' y' ≤ hit C x y' := by
  unfold hit
  split
  · next h =>
    split
    · next h' =>
      obtain ⟨i, hi, _⟩ := h
      obtain ⟨j, _, hj⟩ := h'
      have hij : i = j := @Subsingleton.elim (Fin 1) _ i j
      subst j
      rw [ite_eq_left ⟨i, hi, hj⟩, one_mul]
    · simp only [mul_zero]
      split <;> norm_num
  · simp only [zero_mul]
    split <;> norm_num

private lemma cross_sum (C : Cover n 0) (x y : Fin 4 → W n) :
    5 * (∑ i, hit C (x i) (y i)) ≤ 25/4 + ∑ i, ∑ j, hit C (x i) (y j) := by
  have h : (∑ i, hit C (x i) (y i))^2 ≤ ∑ i, ∑ j, hit C (x i) (y j) := by
    rw [sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => cross_hit C _ _ _ _
  linarith [sq_nonneg ((∑ i, hit C (x i) (y i)) - 5/2)]

/-- Four distinct singleton/complement pairs rule out zero communication.
Their acceptance probabilities would force too many cross entries to be accepted. -/
theorem positive (P : Protocol n c Ω) (hn : 4 ≤ n) : 1 ≤ c := by
  cases c with
  | succ c => exact Nat.succ_pos _
  | zero =>
    let f : Fin 4 → Fin n := Fin.castLE hn
    let x : Fin 4 → W n := fun i t => decide (t = f i)
    let y : Fin 4 → W n := fun i t => decide (t ≠ f i)
    let e : Fin 4 → Fin 4 → ℝ := fun i j =>
      ∑ r, P.weight r * hit (P.cover r) (x i) (y j)
    have diag : ∀ i, 2/3 ≤ e i i := by
      intro i
      apply P.yes
      intro t ht
      simp [x] at ht
      simp [y, ht]
    have off : ∀ i j, i ≠ j → e i j ≤ 1/3 := by
      intro i j hij
      apply P.no
      have hne : f i ≠ f j := fun he => hij (Fin.ext (congrArg (fun t : Fin n => t.val) he))
      refine ⟨f i, by simp [x, y, hne], ?_⟩
      intro t ht
      simpa [x] using ht.1
    have lb : (8:ℝ)/3 ≤ ∑ i, e i i := by
      rw [show (8:ℝ)/3 = 4 * (2/3) by norm_num]
      simpa [Finset.sum_const] using
        (Finset.sum_le_sum (s := Finset.univ) (fun i _ => diag i))
    have ub : (∑ i, ∑ j, e i j) ≤ (∑ i, e i i) + 4 := by
      have row (i : Fin 4) : (∑ j, e i j) ≤ e i i + 1 := by
        calc
          _ ≤ ∑ j : Fin 4, ((1:ℝ)/3 + if j = i then e i i - 1/3 else 0) := by
            apply Finset.sum_le_sum
            intro j _
            by_cases he : j = i
            · subst j; simp
            · simpa [he] using off i j (Ne.symm he)
          _ = _ := by simp [Finset.sum_add_distrib]; ring
      simpa [Finset.sum_add_distrib] using
        (Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i))
    have sumH : 5 * (∑ i, e i i) ≤ 25/4 + ∑ i, ∑ j, e i j := by
      have h := Finset.sum_le_sum (s := Finset.univ)
        (fun r _ => mul_le_mul_of_nonneg_left (cross_sum (P.cover r) x y) (P.nonneg r))
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.total, one_mul] at h
      simp only [e]
      rw [Finset.sum_comm]
      conv_rhs =>
        arg 2
        enter [2, i]
        rw [Finset.sum_comm]
      conv_rhs =>
        arg 2
        rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
      rw [Finset.mul_sum]
      simp only [mul_left_comm (5:ℝ)]
      exact h
    linarith

end UAM
