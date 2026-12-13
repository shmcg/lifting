/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.ZeroExpansion
import Mathlib.Tactic.Ring

/-!
# A dimension-independent Möbius zero-test

For a family of s nonempty sets, project to at most s representatives.
Put D = 1 + ⌈log₂(s+1)⌉ and L = ⌈log₂ D⌉. At scale i the coordinate
budget is 2^(L+2^i). The step from i+1 to i uses k = 2^(2^i) and
h = 2^(L-i). Thus k^h always exceeds the number of rows, while
the accumulated guard width k h fits the new coordinate budget.
The sum of the stage costs is at most 8 D (L+1) bits.
-/

public section

namespace Cslib.Communication.Hierarchy.AM

open Finset

variable {α : Type} [DecidableEq α]

namespace ZeroTest

private def bits (L i : ℕ) : ℕ :=
  (2+2*i)*2^L + (L+1)*(2*2^L - 2*2^(L-i))

private theorem bits_step {L i : ℕ} (hi : i+1 ≤ L) :
    (L + 2^(i+1) + 1) * 2^(L-i) + bits L i = bits L (i+1) := by
  have hpow : 2^(i+1) * 2^(L-i) = 2*2^L := by
    rw [← pow_add, show i+1+(L-i) = L+1 by omega, pow_succ']
  have hdiff : 2 * 2^(L-(i+1)) = 2^(L-i) := by
    rw [← pow_succ', show L-(i+1)+1 = L-i by omega]
  have hle : 2^(L-i) ≤ (2:ℕ)^L :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hsub : 2*2^L - 2*2^(L-(i+1)) = (2*2^L - 2*2^(L-i)) + 2^(L-i) := by omega
  unfold bits
  rw [hsub, add_mul (L + 2^(i+1)), add_mul L (2^(i+1)), hpow]
  ring

private theorem schedule {F : Finset (Finset α)} {L : ℕ} (hf : F.card < 2^(2^L))
    (i : ℕ) (hi : i ≤ L) (A : Finset α) (ha : A.card ≤ 2^(L+2^i)) :
    Test F A (2 ^ bits L i) := by
  induction i generalizing A with
  | zero =>
    refine (direct F A).mono (Nat.pow_le_pow_right (by decide) (ha.trans ?_))
    simp [bits, pow_succ']
  | succ i ih =>
    let k := 2^(2^i)
    let h := 2^(L-i)
    have hrow : F.card < k^h := by
      unfold k h
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.add_sub_of_le (by omega : i ≤ L)]
      exact hf
    have hguard : k*h ≤ 2^(L+2^i) := by
      unfold k h
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply (stage ha hrow (fun J hj => ih (by omega) J (hj.trans hguard))).mono
    have hcost : 2^(L+2^(i+1)) + 1 ≤ 2^(L+2^(i+1)+1) := by
      rw [pow_succ _ (L+2^(i+1))]
      have := Nat.two_pow_pos (L+2^(i+1))
      omega
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcost h)).trans ?_
    unfold h
    rw [← pow_mul, ← pow_add, bits_step hi]

private theorem bits_bound {D : ℕ} (hd : 0 < D) :
    bits (Nat.clog 2 D) (Nat.clog 2 D) ≤ 8 * D * (Nat.clog 2 D + 1) := by
  let L := Nat.clog 2 D
  have hpow : 2^L ≤ 2*D := by
    by_cases hs : 1 < D
    · have hl : 0 < L := Nat.clog_pos (by decide) hs
      rw [← Nat.succ_pred_eq_of_pos hl, Nat.pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self 2 hs).le
    · have he : D = 1 := by omega
      subst D
      simp [L]
  calc
    bits L L ≤ (2+2*L) * 2^L + (L+1)*(2*2^L) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _
    _ ≤ (2+2*L) * (2*D) + (L+1)*(2*(2*D)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hpow)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow))
    _ = 8*D*(L+1) := by ring

/-- Any collection of at most s+1 rows admits an emptiness test for at most s
chosen coordinates. No assumptions on row lengths or their intersections. -/
theorem test_subset {F : Finset (Finset α)} {A : Finset α} {s : ℕ}
    (hf : F.card ≤ s+1) (ha : A.card ≤ s) : Test F A (2 ^ testBits s) := by
  let D := Nat.clog 2 (s+1)+1
  let L := Nat.clog 2 D
  have hD : s+1 < 2^D := (Nat.le_pow_clog (by decide : 1 < 2) (s+1)).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hr : s+1 < 2^(2^L) := hD.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_pow_clog (by decide) D))
  have hc : A.card ≤ 2^(L+2^L) := (ha.trans (Nat.le_succ _)).trans
    (hr.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))
  exact (schedule (hf.trans_lt hr) L le_rfl A hc).mono
    (Nat.pow_le_pow_right (by decide) (bits_bound (Nat.succ_pos _)))

end ZeroTest

/-- Sam McGuire's Möbius zero-test. For any s nonempty sets, there is a
real multilinear test of weight at most 2^O(log(s+2) log log(s+4))
that equals one at the origin and zero on the family. -/
theorem zero_test (F : Finset (Finset α)) (h : ∅ ∉ F) :
    ∃ P : Finset α → ℝ, Weight P (2 ^ testBits F.card) ∧ P ∅ = 1 ∧ ∀ A ∈ F, P A = 0 := by
  have hn (S : ↥F) : ∃ i, i ∈ S.val := ne_empty_iff_nonempty.mp fun he => h (he ▸ S.property)
  choose f hf using hn
  let A := F.attach.image f
  have ha : A.card ≤ F.card := card_image_le.trans card_attach.le
  obtain ⟨P, hw, he⟩ := ZeroTest.test_subset (card_insert_le ∅ F) ha
  refine ⟨P, hw, by simpa using he ∅ (mem_insert_self _ _), fun S hs => ?_⟩
  rw [he S (mem_insert_of_mem hs)]
  apply ite_eq_right
  intro hd
  exact disjoint_left.mp hd (mem_image_of_mem f (mem_attach F ⟨S,hs⟩)) (hf ⟨S,hs⟩)

end Cslib.Communication.Hierarchy.AM
