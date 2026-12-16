/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Kernel
public import Lifting.AM.UAM.Potential
public import Lifting.AM.UAM.Transcript
public import Lifting.AM.UAM.Problem

/-! # The randomized search as a family of transcript laws

Alice and Bob may use different splits. This is essential for the
one-intersection comparison. Acceptance certifies a common label for
every pair of splits, without a reliability assumption.
-/

@[expose] public section

noncomputable section
namespace UAM

variable {n c : ℕ} (C : Cover n c)

def search (d d' x y : W n) : Out c → ℝ :=
  prob (leftK (score C) (C.A x) d) (rightK (score C) (C.B y) d') (C.A x) (C.B y)

theorem search_nonneg (d d' x y : W n) (z : Out c) :
    0 ≤ search C d d' x y z :=
  prob_nonneg _ _ _ _ (fun h i => (leftK_pos _ _ _ h i).le)
    (fun h i => (rightK_pos _ _ _ h i).le) z

theorem search_sum (d d' x y : W n) : ∑ z, search C d d' x y z = 1 :=
  prob_sum _ _ _ _ (leftK_sum _ _ _) (rightK_sum _ _ _)

theorem search_factor :
    ∃ l r : W n → W n → Out c → ℝ, ∀ d d' x y z,
      search C d d' x y z = l d x z * r d' y z :=
  ⟨fun d x => left (leftK (score C) (C.A x) d) (C.A x),
   fun d y => right (rightK (score C) (C.B y) d) (C.B y), fun _ _ _ _ _ => rfl⟩

def accept (d d' x y : W n) : ℝ :=
  ∑ z, if event z then search C d d' x y z else 0

theorem accept_nonneg (d d' x y : W n) : 0 ≤ accept C d d' x y := by
  apply Finset.sum_nonneg
  intro z _
  exact ite_nonneg (search_nonneg C d d' x y z) le_rfl

theorem witness_of_passed (A B : Lab c → Bool) (z : Trace c) (h : passed A B z = true) :
    ∃ i, A i = true ∧ B i = true := by
  simp only [passed, event, aliceFlags, bobFlags, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨ha, hb⟩, ⟨i, hi⟩ | ⟨i, hi⟩⟩
  · exact ⟨_, hi, hb i⟩
  · exact ⟨_, ha i, hi⟩

theorem accept_le_hit (d d' x y : W n) : accept C d d' x y ≤ hit C x y := by
  unfold hit
  split
  · rw [← search_sum C d d' x y]
    apply Finset.sum_le_sum
    intro z _
    split
    · exact le_rfl
    · exact search_nonneg C d d' x y z
  · rename_i hn
    unfold accept search
    rw [prob_accept]
    have h (z : Trace c) : ¬passed (C.A x) (C.B y) z = true :=
      fun hp => hn (witness_of_passed _ _ z hp)
    simp [h]

end UAM
