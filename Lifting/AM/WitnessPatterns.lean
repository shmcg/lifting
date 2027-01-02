/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.ZeroTest
public import Lifting.AM.WitnessBound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# How many distinct ambiguous witness sets must occur?

The weight lower bound applies to any separator. Combining it with the
Möbius zero-test gives a bound in terms of the number of distinct sets of
accepting labels on negative inputs. The simultaneously obtained multiplicity
bound instead counts distinct sizes of such sets.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM

open Finset
open scoped Classical

variable {c d n : ℕ} {F : Finset (Finset (Fin (2^c)))}

private theorem weight_bits {a : ℕ}
    (h : 2^d ≤ 20 * (1 + (2^c+1) * (2^a)^2)) :
    d ≤ c + 2 * a + 6 := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  have hc : 1 ≤ 2^c := Nat.one_le_pow _ _ (by decide)
  have hu : 1 ≤ (2^a)^2 := Nat.one_le_pow _ _ (Nat.two_pow_pos _)
  have ht : (2^a)^2 ≤ 2^c * (2^a)^2 := Nat.le_mul_of_pos_left _ hc
  rw [pow_add, pow_add, Nat.mul_comm 2 a, pow_mul]
  exact h.trans (by nlinarith)

theorem HardFamily.pattern_bits (h : HardFamily d F) (hn : ∅ ∉ F) :
    d ≤ c + 2 * testBits F.card + 6 := by
  obtain ⟨P, hw, he, hz⟩ := zero_test F hn
  have hl := h P _ hw.coeffBound he hz
  rw [Fintype.card_fin] at hl
  exact weight_bits (by exact_mod_cast hl)

theorem HardFamily.multiplicity_bits (h : HardFamily d F) (hn : ∅ ∉ F) :
    d ≤ c + 2 * ((c+1) * (multiplicities F).card) + 6 := by
  have hl := h.multiplicity_bound hn
  rw [Fintype.card_fin] at hl
  apply weight_bits
  apply hl.trans
  rw [pow_mul]
  have hc : 1 + 2^c ≤ 2^(c+1) := by
    have := Nat.two_pow_pos c
    rw [pow_succ]
    omega
  exact Nat.mul_le_mul_left 20 (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hc _) _)) _)

/-- Logarithmic upper bound on the weight exponent for a family of size
at most the number of pairs of n-bit inputs. -/
theorem testBits_le_log {s : ℕ} (h : s ≤ 2^(n+n)) :
    testBits s ≤ 8 * (Nat.clog 2 (s+1)+1) * (Nat.clog 2 (n+1)+2) := by
  have hs : Nat.clog 2 (s+1) ≤ n+n+1 := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    have := Nat.two_pow_pos (n+n)
    rw [pow_succ]
    omega
  have he : Nat.clog 2 (Nat.clog 2 (s+1)+1) ≤ Nat.clog 2 (n+1)+1 := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    have := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
    rw [pow_succ]
    omega
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ he)

variable {R : Type} [Fintype R] [Nonempty R]

private theorem ambOn_card (N : Word n → Word n → Prop) (A B : Fin (2^c) → Word n → Prop) :
    (ambiguousOn N A B).card ≤ 2^(n+n) := by
  apply card_image_le.trans
  apply (card_le_univ _).trans
  simp [Word, pow_add]

/-- Many distinct witness sets and multiplicities already occur on N.
The bound uses no hypotheses on inputs outside the promise. -/
theorem SeparatorOn.witness_patterns {R : Type} [Fintype R] [Nonempty R] {d n c : ℕ}
    {N : Word n → Word n → Prop} (ψ : SeparatorOn (disj n) N d)
    (A : R → Fin (2^c) → Word n → Prop) (B : R → Fin (2^c) → Word n → Prop)
    (hc : ∀ x y, disj n x y → 2/3 ≤ prob (fun r => ∃ i, A r i x ∧ B r i y))
    (hs : ∀ x y, N x y → prob (fun r => ∃ i, A r i x ∧ B r i y) ≤ 1/3) :
    1/4 ≤ prob (fun r =>
      let F := ambiguousOn N (A r) (B r)
      d ≤ c + 16 * (Nat.clog 2 (F.card+1)+1) * (Nat.clog 2 (n+1)+2) + 6 ∧
      d ≤ c + 2 * ((c+1) * (multiplicities F).card) + 6) := by
  apply (ψ.witness_bound A B hc hs).trans
  apply prob_mono
  intro r h
  have hn := empty_notMem_ambiguous (fun x y => ¬ N x y) (A r) (B r)
  refine ⟨(h.pattern_bits hn).trans ?_, h.multiplicity_bits hn⟩
  have ht := testBits_le_log (ambOn_card N (A r) (B r))
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  exact (Nat.mul_le_mul_left 2 ht).trans_eq (by ring)

/-- At least a quarter of tapes require both a large number of distinct
multiplicities and a large number of distinct ambiguous witness sets.
The conclusion follows directly from a separator of exponent d. -/
theorem Separator.witness_patterns (ψ : Separator (disj n) d)
    (A : R → Fin (2^c) → Word n → Prop) (B : R → Fin (2^c) → Word n → Prop)
    (hc : ∀ x y, disj n x y → 2/3 ≤ prob (fun r => ∃ i, A r i x ∧ B r i y))
    (hs : ∀ x y, ¬ disj n x y → prob (fun r => ∃ i, A r i x ∧ B r i y) ≤ 1/3) :
    1/4 ≤ prob (fun r =>
      let F := ambiguous (disj n) (A r) (B r)
      d ≤ c + 16 * (Nat.clog 2 (F.card+1)+1) * (Nat.clog 2 (n+1)+2) + 6 ∧
      d ≤ c + 2 * ((c+1) * (multiplicities F).card) + 6) := by
  let φ : SeparatorOn (disj n) (fun x y => ¬ disj n x y) d := ⟨ψ.eval, ψ.rect, ψ.gap⟩
  simpa only [ambiguousOn, not_not] using φ.witness_patterns A B hc hs

end Cslib.Communication.Hierarchy.AM
