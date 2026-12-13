/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Amplify
public import Lifting.Hierarchy.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Arthur–Merlin cost of inner product from Walsh rigidity

After amplification, averaging fixes a single public tape with few mistakes.
Approximating that tape's union of rectangles consumes the other half of
the error budget. The logarithm of the resulting rank is linear in cost.
-/

public section

namespace Cslib.Communication.Hierarchy.AM

open Finset
open scoped Classical

variable {R X Y : Type} [Fintype R] [Nonempty R] [Fintype X] [Fintype Y]

private theorem card_bad (E : R → Prop) (hp : prob E ≤ 1/2^33) :
    2^33 * (univ.filter E).card ≤ Fintype.card R := by
  unfold prob at hp
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm] at hp
  exact_mod_cast hp

private theorem fix_tape {t : ℕ} {f : X → Y → Prop}
    (hf : Has t (1-1/2^33) (1/2^33) f) :
    ∃ g : X → Y → Prop, S 1 t g ∧
      2^33 * errors (sign f) (sign g) ≤ Fintype.card (X × Y) := by
  obtain ⟨R, i, j, g, hg, hyes, hno⟩ := hf
  let bad (p : X × Y) (r : R) := sign f p.1 p.2 ≠ sign (g r) p.1 p.2
  have hbad (p : X × Y) : prob (bad p) ≤ 1/2^33 := by
    rcases p with ⟨x, y⟩
    by_cases h : f x y
    · refine (prob_mono (F := fun r => ¬ g r x y) ?_).trans ?_
      · intro r hr hy
        exact hr (by simp [sign, h, hy])
      rw [prob_not]
      exact sub_le_comm.mp (hyes x y h)
    · refine (prob_mono (F := fun r => g r x y) ?_).trans (hno x y h)
      intro r hr
      by_contra hy
      exact hr (by simp [sign, h, hy])
  have hsum : (∑ r, 2^33 * errors (sign f) (sign (g r))) ≤ ∑ _ : R, Fintype.card (X × Y) := by
    calc
      _ = ∑ p : X × Y, 2^33 * (@filter R (bad p) (fun _ => Classical.propDecidable _) univ).card := by
        simp only [errors, card_filter, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
        by_cases e : bad p r
        · exact congrArg ((2^33:ℕ) * ·) ((ite_eq_left e).trans (ite_eq_left e).symm)
        · exact congrArg ((2^33:ℕ) * ·) ((ite_eq_right e).trans (ite_eq_right e).symm)
      _ ≤ ∑ _ : X × Y, Fintype.card R :=
        sum_le_sum fun p _ => card_bad (bad p) (hbad p)
      _ = _ := by simp [Nat.mul_comm]
  by_contra! h
  exact hsum.not_gt (sum_lt_sum_of_nonempty univ_nonempty fun r _ => h _ (hg r))

private theorem errors_triangle (A B D : Matrix X Y (ZMod 3)) :
    errors A D ≤ errors A B + errors B D := by
  unfold errors
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro p h
  by_cases he : A p.1 p.2 = B p.1 p.2
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun h' =>
      (mem_filter.mp h).2 (he.trans h')⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, he⟩)

/-- Constant-error AM protocols give low-rank approximations over the
ternary field at the Walsh rigidity threshold. -/
theorem am_sign_approximation : ∃ C : ℕ,
    ∀ {X Y : Type} [Fintype X] [Fintype Y] {t : ℕ} {f : X → Y → Prop},
    Has t (3/5) (2/5) f → ∃ B : Matrix X Y (ZMod 3),
      2^32 * errors (sign f) B ≤ Fintype.card (X × Y) ∧ B.rank ≤ 2^(C*(t+1)) := by
  obtain ⟨K, hK⟩ := amplify
  refine ⟨5951 * (K+1), ?_⟩
  intro X Y _ _ t f hf
  obtain ⟨g, hg, hgerr⟩ := fix_tape (hK hf)
  obtain ⟨B, hB, hrank⟩ := union_sign_approximation hg
  refine ⟨B, ?_, hrank.trans (Nat.pow_le_pow_right (by decide) ?_)⟩
  · have := errors_triangle (sign f) (sign g) B
    omega
  · rw [Nat.mul_assoc 5951 (K+1) (t+1), Nat.succ_mul K (t+1)]
    exact Nat.mul_le_mul_left _ (by omega)

/-- Walsh rigidity implies an AM lower bound of order √m for inner product. -/
theorem ip_lower (rigid : WalshRigidity) : ∃ C : ℕ, ∀ m t : ℕ, 16 ≤ m →
    Has t (3/5) (2/5) (ip m) → m ≤ C*(t+1)^2 := by
  obtain ⟨A, _, hA⟩ := rigid
  obtain ⟨B, hB⟩ := am_sign_approximation
  refine ⟨A*(B+1)^2, ?_⟩
  intro m t hm h
  obtain ⟨M, he, hr⟩ := hB h
  apply (hA m hm M _ he hr).trans
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [Nat.succ_mul]
  omega

/-- Adding the two mask bits preserves the inner product lower bound. -/
theorem masked_lower (rigid : WalshRigidity) : ∃ C : ℕ, ∀ m t : ℕ, 16 ≤ m →
    Has t (3/5) (2/5) (masked m) → m ≤ C*(t+1)^2 := by
  obtain ⟨C, hC⟩ := ip_lower rigid
  refine ⟨C, ?_⟩
  intro m t hm h
  obtain ⟨R, i, j, g, hg, hyes, hno⟩ := h
  let lift (x : Word m) : Side m := (x, false)
  have eq (x y : Word m) : masked m (lift x) (lift y) ↔ ip m x y := by
    simp [masked, value, ip, lift, Bool.add_eq_xor]
  exact hC m t hm ⟨R, i, j, fun r x y => g r (lift x) (lift y),
    fun r => (hg r).pull lift lift,
    fun x y h => hyes _ _ ((eq x y).mpr h),
    fun x y h => hno _ _ (mt (eq x y).mp h)⟩

end Cslib.Communication.Hierarchy.AM
