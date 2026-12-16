/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Potential
public import Lifting.AM.UAM.Path

/-!
# Pathwise completeness of the paired search

A safe proposal has both labels active on the sending side and its two
scores are close to those of the fixed common witness. Unless either
proposer finds that witness, the expected log gap drops at each step.
-/

@[expose] public section

noncomputable section
namespace UAM

variable {n c : ℕ}

def safeAt (C : Cover n c) (D x y : W n) (w : Lab c)
    (h : List (Pair c)) (ij : Pair c) : Prop :=
  C.A x ij.1 = true ∧ C.B y ij.2 = true ∧
    smooth (tau c) D (score C h ij.1) ≤ smooth (tau c) D (score C h w) + 0.04 ∧
    1 - smooth (tau c) D (score C h ij.2) ≤ 1 - smooth (tau c) D (score C h w) + 0.04

private lemma safe_active {C : Cover n c} {D x y : W n} {w : Lab c}
    {r : ℕ} {h : List (Pair c)} {z : Fin r → Pair c}
    (hs : Along (safeAt C D x y w) h z) :
    ∀ t, C.A x (z t).1 = true ∧ C.B y (z t).2 = true := by
  induction r generalizing h with
  | zero => exact fun t => Fin.elim0 t
  | succ r ih =>
    rw [Along] at hs
    intro t
    refine Fin.cases ?_ (fun i => ?_) t
    · exact ⟨hs.1.1, hs.1.2.1⟩
    · exact ih hs.2 i

private lemma no_hit {C : Cover n c} {D x y : W n} {w : Lab c}
    {r : ℕ} {h : List (Pair c)} {z : Fin r → Pair c}
    (hg : good C D x y) (haw : C.A x w = true) (hbw : C.B y w = true)
    (hs : Along (safeAt C D x y w) h z)
    (hmiss : ∀ t, (z t).1 ≠ w ∧ (z t).2 ≠ w) :
    (r:ℝ) * 0.1 ≤ potential C D w h := by
  induction r generalizing h with
  | zero =>
    simpa using potential_nonneg C D w h
  | succ r ih =>
    rw [Along] at hs
    obtain ⟨⟨hai,hbj,hsi,hsj⟩, ht⟩ := hs
    obtain ⟨hi,hj⟩ := hmiss 0
    have hp := potential_drop hg h (z 0).1 (z 0).2 w hi hj hai hbj haw hbw hsi hsj
    have hq := ih ht (fun i => hmiss i.succ)
    rw [Nat.cast_succ]
    linarith only [hp,hq]

lemma passed_of_safe {C : Cover n c} {D x y : W n} {w : Lab c} {z : Trace c}
    (hg : good C D x y) (haw : C.A x w = true) (hbw : C.B y w = true)
    (hs : Along (safeAt C D x y w) [] z) :
    passed (C.A x) (C.B y) z = true := by
  have hhit : ∃ t, (z t).1 = w ∨ (z t).2 = w := by
    by_contra hn
    have hmiss : ∀ t, (z t).1 ≠ w ∧ (z t).2 ≠ w :=
      fun t => ⟨fun ht => hn ⟨t, Or.inl ht⟩, fun ht => hn ⟨t, Or.inr ht⟩⟩
    have h := (no_hit hg haw hbw hs hmiss).trans (potential_init C D w)
    unfold rounds at h
    push_cast at h
    linarith [show (0:ℝ) ≤ c from Nat.cast_nonneg c]
  simp only [passed, event, aliceFlags, bobFlags, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  refine ⟨⟨fun t => (safe_active hs t).1, fun t => (safe_active hs t).2⟩, ?_⟩
  obtain ⟨t,h|h⟩ := hhit
  · exact Or.inr ⟨t, h.symm ▸ hbw⟩
  · exact Or.inl ⟨t, h.symm ▸ haw⟩

end UAM
