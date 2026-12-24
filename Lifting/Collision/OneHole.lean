module

public import Lifting.Collision.Round
public import Lifting.Collision.Iterate
public import Lifting.Collision.Conical
public import Lifting.Collision.Parameters
public import Lifting.Collision.Combine

/-!
# Capacity of one target hole

The same real functional works for every list at a given size budget.
The labels can be chosen separately on every intersection.
-/
@[expose] public section

namespace Collision
open Finset
open scoped Classical

/-- Every compatible list of at most 2^a rectangles has total weight
at most k-1 plus 2^(-a-1). The functional is bounded on all rectangles. -/
theorem oneHoleStrong (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℕ, ∀ {n ℓ a : ℕ}, 0 < ℓ → n = k * 2^ℓ + 1 → ℓ ≤ a →
    C * a^3 ≤ 2^ℓ →
    ∃ L : (Raw n ℓ → Raw n ℓ → ℝ) →ₗ[ℝ] ℝ, L (fun _ _ => 1) = 1 ∧
    (∀ A B, |L (rect A B)| ≤ 1) ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I ≤ 2^a →
      ∀ A B : I → Finset (Raw n ℓ),
      (∀ e : Fin k → I, Function.Injective e →
        ∃ w : Fin (k+1) → Fin n, Function.Injective w ∧
          ∀ x y, (∀ j, x ∈ A (e j) ∧ y ∈ B (e j)) →
            ∀ i j, z x y (w i) = z x y (w j)) →
      (∑ i, L (rect (A i) (B i))) ≤ (k:ℝ) - 1 + 1 / (2:ℝ)^(a+1) := by
  obtain ⟨C,hC⟩ := parameters k (shrinkCost k) hk
  refine ⟨C,?_⟩
  intro n ℓ a hl hn hla hlarge
  obtain ⟨t,r,ht,hr,hp,hbudget⟩ := hC hl hla hlarge
  obtain ⟨L,h1,hL⟩ := functional (n := n) hl
  refine ⟨L,h1,?_,?_⟩
  · intro A B
    refine (hL A B).1.trans (Real.sqrt_le_one.mpr ?_)
    apply (div_le_one (by exact_mod_cast Fintype.card_pos)).mpr
    exact_mod_cast card_le_univ A
  intro I instI instD hI A B hcompat
  obtain ⟨E⟩ := make_edges hk A B hcompat
  obtain ⟨bad,hbad,hgood⟩ := badRows (rows A) E.E E.partner hI hr
  have : NeZero t := ⟨ht.ne'⟩
  have hn2 : 2 ≤ n := by
    have : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    nlinarith
  have : Nonempty (Pair n) :=
    ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩), Fin.ne_of_val_ne (by simp)⟩⟩
  let w := (k+18)*ℓ
  let b := a + w * (k*(k+1)*t)
  let g := w * ((k+1)*t^2)
  have hg : Fintype.card (Common n ℓ k t) ≤ 2^g := (word_size hn hl).2
  have htag : Fintype.card (LocalMsg n ℓ k t) ≤ 2^(w * (k*(k+1)*t)) :=
    (word_size hn hl).2
  have hb : Fintype.card (I × LocalMsg n ℓ k t) ≤ 2^b := by
    unfold b
    rw [Fintype.card_prod, pow_add]
    exact Nat.mul_le_mul hI htag
  have hH : leaves n ℓ k t b ≤ 2^(g + shrinkCost k*(b+1)^2) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hg
  have hpair : Fintype.card (Pair n) ≤ 2^(2*w) := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fin, two_mul, pow_add]
    have hw : n ≤ 2^w := (word_size (r := 0) hn hl).1
    exact Nat.mul_le_mul hw hw
  have hD : charges n ℓ k t ≤ 2^(b + 2*w) := by
    rw [pow_add]
    exact Nat.mul_le_mul (htag.trans <| Nat.pow_le_pow_right (by decide)
      (Nat.le_add_left _ _)) hpair
  refine combine hk (hl.trans_le hla) hI hH hD hbudget L h1
    (fun C D => (hL C D).1) A B bad hbad ?_
  refine iterate hk hI (by positivity) L (fun C D => (hL C D).2.1)
    A B (univ \ bad) ?_
  intro S T U hS hU hm
  exact step hk E hb hp L (fun C D => (hL C D).2.2) S T U
    (fun x hx => hgood x (mem_sdiff.mp (hS hx)).2) hU hm

/-- The capacity bound in the form needed for protocol partitions. -/
theorem oneHole (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℕ, ∀ {n ℓ a : ℕ}, 0 < ℓ → n = k * 2^ℓ + 1 → ℓ ≤ a →
    C * a^3 ≤ 2^ℓ →
    ∃ L : (Raw n ℓ → Raw n ℓ → ℝ) →ₗ[ℝ] ℝ, L (fun _ _ => 1) = 1 ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I ≤ 2^a →
      ∀ A B : I → Finset (Raw n ℓ),
      (∀ e : Fin k → I, Function.Injective e →
        ∃ w : Fin (k+1) → Fin n, Function.Injective w ∧
          ∀ x y, (∀ j, x ∈ A (e j) ∧ y ∈ B (e j)) →
            ∀ i j, z x y (w i) = z x y (w j)) →
      (∑ i, L (rect (A i) (B i))) ≤ (k:ℝ) - 1 + 1 / (2:ℝ)^(a+1) := by
  obtain ⟨C,hC⟩ := oneHoleStrong k hk
  refine ⟨C,?_⟩
  intro n ℓ a hl hn hla hc
  obtain ⟨L,h1,-,h⟩ := hC hl hn hla hc
  exact ⟨L,h1,h⟩
end Collision
