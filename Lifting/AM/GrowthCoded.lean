/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.GrowthBase
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Growth for the coded reduction

Here t is the log width, s(t) the log height, and the coding overhead D is
constant. The lower bound on the cost A(t) is Ω(t√s(t)) infinitely often.
-/

public section

namespace Cslib.Communication.Hierarchy.AM

open Filter

private theorem coded_bound (D q s r u b : ℕ)
    (hlarge : 64*D^3 ≤ D*q) (hs : s ≤ D*q)
    (hr : 1 ≤ r) (hr' : s ≤ D*(r+1)) (hs' : 1 ≤ s)
    (hl : 1 * r * q^2 ≤ (1+1) * (u+1)^2) (hu : u ≤ s + b) :
    (D*q)^2*s ≤ 16*D^3*b^2 := by
  have hsr : s ≤ D*(2*r) := hr'.trans (Nat.mul_le_mul_left _ (by omega))
  have hu2 : (u+1)^2 ≤ 8*s^2 + 2*b^2 := by
    apply (Nat.pow_le_pow_left (show u+1 ≤ 2*s+b by omega) 2).trans
    nlinarith only [sq_nonneg ((2:ℤ)*s-b)]
  have haux : (D*q)^2*s ≤ 32*D^3*s^2 + 8*D^3*b^2 := by
    calc
      (D*q)^2*s ≤ (D*q)^2 * (D*(2*r)) := Nat.mul_le_mul_left _ hsr
      _ = (2*D^3) * (1 * r * q^2) := by ring
      _ ≤ (2*D^3) * ((1+1)*(u+1)^2) := Nat.mul_le_mul_left _ hl
      _ ≤ (2*D^3) * ((1+1)*(8*s^2+2*b^2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu2)
      _ = 32*D^3*s^2 + 8*D^3*b^2 := by ring
  have hsmall : 64*D^3*s^2 ≤ (D*q)^2*s := by
    simpa only [pow_two, Nat.mul_assoc] using Nat.mul_le_mul_right s (Nat.mul_le_mul hlarge hs)
  rw [Nat.mul_assoc 64] at hsmall
  rw [Nat.mul_assoc 32, Nat.mul_assoc 8] at haux
  rw [Nat.mul_assoc 16]
  omega

/-- Simultaneous lower bound for any growing log-height bounded by the log-width.
There is no assumption on how slowly the log-height grows. -/
theorem growth_tribes (p A s : ℕ → ℕ) (C D : ℕ) (hD : 1 ≤ D)
    (hlo : ∀ᶠ m in atTop, m ≤ C * (p m + 1)^2) (hdiv : Tendsto s atTop atTop)
    (hs : ∀ᶠ t in atTop, s t ≤ t)
    (hstep : ∀ᶠ m in atTop, ∀ r t : ℕ, 1 ≤ r → D*r ≤ s t → D*(p m+1) ≤ t →
      p (r*m) ≤ s t + A t) :
    ∃ K : ℕ, 0 < K ∧ ∀ T, ∃ t≥T, t^2*s t ≤ K*(A t)^2 := by
  let t (m : ℕ) := D*(p m+1)
  have hbig : Tendsto t atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [(budget_tendsto hlo).eventually (eventually_ge_atTop b)] with m hm
    exact hm.trans (Nat.le_mul_of_pos_left _ hD)
  let r (m : ℕ) := s (t m) / D
  have hr : ∀ᶠ m in atTop, 1 ≤ r m := by
    filter_upwards [(hdiv.comp hbig).eventually (eventually_ge_atTop D)] with m hm
    exact (Nat.le_div_iff_mul_le hD).mpr ((one_mul D).le.trans hm)
  refine ⟨16*D^3, Nat.mul_pos (by decide) (Nat.pow_pos hD), fun T => ?_⟩
  obtain ⟨m, ⟨hrm, hsm, hstepm, ht, htm⟩, h⟩ :=
    growth_step 1 le_rfl hlo hr _ (hr.and ((hbig.eventually hs).and
      (hstep.and ((hbig.eventually (eventually_ge_atTop (64*D^3))).and
        (hbig.eventually (eventually_ge_atTop T))))))
  have hsize : D * r m ≤ s (t m) := Nat.mul_div_le _ _
  refine ⟨t m, htm, coded_bound D (p m+1) _ (r m) _ _ ht hsm hrm
    (Nat.lt_mul_div_succ _ hD).le ?_ h (hstepm _ _ hrm hsize le_rfl)⟩
  exact hD.trans ((Nat.le_mul_of_pos_right _ hrm).trans hsize)

end Cslib.Communication.Hierarchy.AM
