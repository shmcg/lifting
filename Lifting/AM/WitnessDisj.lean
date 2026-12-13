/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.WitnessPatterns
public import Lifting.AM.Spectral
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/-!
# AM protocols for set disjointness require many patterns of false proofs

Both results quantify over every specific decomposition of the public
samples into labelled rectangles. A tape may use repeated or empty rectangles.
-/

public section

namespace Cslib.Communication.Hierarchy.AM

variable {R : Type} [Fintype R] [Nonempty R] {n c d : ℕ}

/-- For at least one quarter of the public tapes of a cost-c protocol,
every zero-test of real coefficient weight w on ambiguous negative inputs
satisfies 2ᵈ ≤ 20 (1 + (2ᶜ+1) w²), where d can be of order √n. -/
theorem disj_witness_bound (hn : 300000 * (d+3)^2 ≤ n)
    (A : R → Fin (2^c) → Word n → Prop) (B : R → Fin (2^c) → Word n → Prop)
    (hc : ∀ x y, disj n x y → 2/3 ≤ prob (fun r => ∃ i, A r i x ∧ B r i y))
    (hs : ∀ x y, ¬ disj n x y → prob (fun r => ∃ i, A r i x ∧ B r i y) ≤ 1/3) :
    1/4 ≤ prob (fun r => HardFamily d (ambiguous (disj n) (A r) (B r))) := by
  obtain ⟨ψ⟩ := disj_separator hn
  exact ψ.witness_bound A B hc hs

/-- The case of set disjointness. For c = o(√n), at least one quarter of
public tapes have 2^Ω(√n / log n) distinct ambiguous sets of witnesses on
negative inputs and Ω(√n / (c+1)) distinct multiplicities there. -/
theorem disj_witness_patterns
    (A : R → Fin (2^c) → Word n → Prop) (B : R → Fin (2^c) → Word n → Prop)
    (hc : ∀ x y, disj n x y → 2/3 ≤ prob (fun r => ∃ i, A r i x ∧ B r i y))
    (hs : ∀ x y, ¬ disj n x y → prob (fun r => ∃ i, A r i x ∧ B r i y) ≤ 1/3) :
    1/4 ≤ prob (fun r =>
      let F := ambiguous (disj n) (A r) (B r)
      Nat.sqrt (n / 300000) ≤ c + 16 * (Nat.clog 2 (F.card+1)+1) * (Nat.clog 2 (n+1)+2) + 9 ∧
      Nat.sqrt (n / 300000) ≤ c + 2 * ((c+1) * (multiplicities F).card) + 9) := by
  by_cases h : 3 ≤ Nat.sqrt (n / 300000)
  · let d := Nat.sqrt (n / 300000) - 3
    have he : d+3 = Nat.sqrt (n / 300000) := Nat.sub_add_cancel h
    have hn : 300000 * (d+3)^2 ≤ n := by
      rw [he, Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 300000)).mp (Nat.sqrt_le' _)
    obtain ⟨ψ⟩ := disj_separator hn
    apply (ψ.witness_patterns A B hc hs).trans
    apply prob_mono
    intro r hr
    dsimp only at hr ⊢
    omega
  · have ht : 1/4 ≤ prob (fun _ : R => True) := by rw [prob_true]; norm_num
    apply ht.trans
    apply prob_mono
    intro r _
    dsimp only
    omega

end Cslib.Communication.Hierarchy.AM
