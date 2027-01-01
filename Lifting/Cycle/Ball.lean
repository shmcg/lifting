module

public import Lifting.FourBit.Algebra.AlgebraRank
public import Lifting.Cycle.Walsh

/-!
# Unisolvence of Hamming balls over any field

The degree filtration is the shifted squarefree span from the four-bit
formalization. A coordinate difference lowers the degree by one, and
shrinks the guaranteed zero ball by at most one. Iterating gives uniqueness
without dividing by factorials or making assumptions on the characteristic.
-/

@[expose] public section
noncomputable section
namespace AlgebraicCycle
open Finset FourBit.Algebra

section
variable {K N : Type*} [Field K] [DecidableEq N] {d : ℕ}

private def diff (i : N) (P : Cube N → K) (z : Cube N) : K :=
  P (Function.update z i true) - P (Function.update z i false)

private theorem below_diff (i : N) {P : Cube N → K} (h : below (d+1) P) :
    below d (diff i P) := by
  unfold below at *
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨t, ht, rfl⟩ := hf
    by_cases hi : i ∈ t
    · have eq : diff i (fun z => ∏ n ∈ t, ((bit (z n) : K) - 1)) =
          fun z => ∏ n ∈ t.erase i, ((bit (z n) : K) - 1) := by
        funext z
        have fix (b : Bool) :
            (∏ n ∈ t, ((bit (Function.update z i b n) : K) - 1)) =
              (bit b - 1) * ∏ n ∈ t.erase i, ((bit (z n) : K) - 1) := by
          rw [← mul_prod_erase t _ hi, Function.update_self]
          congr 1
          apply prod_congr rfl
          intro j hj
          rw [Function.update_of_ne (mem_erase.mp hj).1]
        simp only [diff]
        rw [fix, fix]
        simp [bit]
      rw [eq]
      apply Submodule.subset_span
      refine ⟨t.erase i, ?_, rfl⟩
      rw [card_erase_of_mem hi]
      have := card_pos.mpr (show t.Nonempty from ⟨i,hi⟩)
      omega
    · have eq : diff i (fun z => ∏ n ∈ t, ((bit (z n) : K) - 1)) = 0 := by
        funext z
        apply sub_eq_zero.mpr
        apply prod_congr rfl
        intro j hj
        have hn : j ≠ i := by rintro rfl; contradiction
        rw [Function.update_of_ne hn, Function.update_of_ne hn]
      rw [eq]
      exact Submodule.zero_mem _
  | zero =>
    have eq : diff i (0 : Cube N → K) = 0 := by ext; simp [diff]
    rw [eq]
    exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    have eq : diff i (f + g) = diff i f + diff i g := by
      funext z
      simp only [diff, Pi.add_apply]
      ring
    rw [eq]
    exact Submodule.add_mem _ hf hg
  | smul a f _ hf =>
    have eq : diff i (a • f) = a • diff i f := by
      funext z
      simp only [diff, Pi.smul_apply, smul_sub]
    rw [eq]
    exact Submodule.smul_mem _ _ hf

variable [Fintype N]

private theorem constant_of_diff_zero (P : Cube N → K)
    (h : ∀ i z, diff i P z = 0) (c z : Cube N) : P z = P c := by
  let partialWord (s : Finset N) (j : N) : Bool := if j ∈ s then z j else c j
  have one (i : N) (w : Cube N) (b : Bool) : P (Function.update w i b) = P w := by
    have both : ∀ x y, P (Function.update w i x) = P (Function.update w i y) := by
      intro x y
      cases x <;> cases y
      · rfl
      · exact (sub_eq_zero.mp (h i w)).symm
      · exact sub_eq_zero.mp (h i w)
      · rfl
    rw [both b (w i), Function.update_eq_self]
  have aux (s : Finset N) : P (partialWord s) = P c := by
    induction s using Finset.induction_on with
    | empty => simp [partialWord]
    | @insert i s _ ih =>
      have eq : partialWord (insert i s) = Function.update (partialWord s) i (z i) := by
        funext j
        by_cases hji : j = i
        · subst j; simp [partialWord]
        · simp [partialWord, hji]
      rw [eq, one, ih]
  simpa [partialWord] using aux univ

/-- Evaluation on the ball of radius strictly less than d is injective
on polynomials of degree strictly less than d, over every field. -/
theorem zero_of_ball {P : Cube N → K} (c : Cube N)
    (hp : below d P) (hv : ∀ z, (univ.filter fun i => z i ≠ c i).card < d → P z = 0) :
    ∀ z, P z = 0 := by
  induction d generalizing P with
  | zero =>
    have hz : P = 0 := by
      simpa [below] using hp
    simp [hz]
  | succ d ih =>
    have hd (i : N) : ∀ z, diff i P z = 0 := by
      apply ih (below_diff i hp)
      intro z hz
      have fix (b : Bool) : P (Function.update z i b) = 0 := by
        apply hv
        have incl : (univ.filter fun j => Function.update z i b j ≠ c j) ⊆
            insert i (univ.filter fun j => z j ≠ c j) := by
          intro j hj
          by_cases hji : j = i
          · simp [hji]
          · exact mem_insert_of_mem (by simpa [Function.update_of_ne hji] using hj)
        exact lt_of_le_of_lt ((card_le_card incl).trans (card_insert_le _ _))
          (Nat.succ_lt_succ hz)
      rw [diff, fix, fix, sub_self]
    intro z
    rw [constant_of_diff_zero P hd c z]
    exact hv c (by simp)

end

/-- A label is valid outside the ball centered at the rejected word
encoded by a pair of Walsh messages. -/
def ball (k : ℕ) (z : WalshIdx k → Bool) (ans : WalshMsg k × WalshMsg k) : Prop :=
  2^k ≤ (univ.filter fun i => z i ≠ center ans.1 ans.2 i).card

theorem ball_total (k : ℕ) (z : WalshIdx k → Bool) : ∃ a, ball k z a := by
  refine ⟨(code z, code (fun _ => false)), ?_⟩
  simpa [ball] using code_far z (fun _ => false)

theorem ball_hard (K : Type*) [Field K] (k : ℕ) :
    FourBit.Algebra.hard K (ball k) (2^k) := by
  intro P norm valid
  by_contra! allLow
  have hz (a : WalshMsg k × WalshMsg k) : ∀ z, P a z = 0 := by
    apply zero_of_ball (center a.1 a.2) (allLow a)
    exact fun z h => valid a z (not_le.mpr h)
  have hn := norm (fun _ => false)
  simp [hz] at hn

end AlgebraicCycle
