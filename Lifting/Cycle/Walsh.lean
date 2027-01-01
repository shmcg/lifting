module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# A two-message protocol for the XOR obstruction

A word of length `2^(2*k)` correlates with a signed Walsh row by at least
`2^k`. If each party announces one such row, the complement of the XOR of
the two rows is far from the XOR of the inputs. The proof is integral, so
the protocol works independently of the field used for the degree bound.
-/

@[expose] public section
noncomputable section
namespace AlgebraicCycle

open Finset

abbrev WalshIdx (k : ℕ) := Fin (2*k) → Bool
abbrev WalshMsg (k : ℕ) := WalshIdx k × Bool

theorem card_walsh (k : ℕ) : Fintype.card (WalshIdx k) = 2^(2*k) := by
  simp [WalshIdx]

theorem card_msg (k : ℕ) : Fintype.card (WalshMsg k) = 2^(2*k + 1) := by
  rw [pow_succ]
  simp [WalshMsg]

variable {k : ℕ}

namespace Walsh

def sign (b : Bool) : ℤ := if b then -1 else 1

def char (t i : WalshIdx k) : ℤ :=
  ∏ j, sign (t j && i j)

private theorem sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

private theorem char_sq (t i : WalshIdx k) : char t i * char t i = 1 := by
  simp only [char, ← prod_mul_distrib, sign_sq, prod_const_one]

private theorem ortho (i j : WalshIdx k) :
    (∑ t : WalshIdx k, char t i * char t j) =
      if i = j then (2:ℤ)^(2*k) else 0 := by
  let f := fun (b : Fin (2*k)) (e : Bool) => sign (e && i b) * sign (e && j b)
  have localSum (b : Fin (2*k)) :
      (∑ e, f b e) = if i b = j b then 2 else 0 := by
    cases hi : i b <;> cases hj : j b <;> norm_num [Fintype.sum_bool, f, sign, hi, hj]
  have eq : (∑ t : WalshIdx k, char t i * char t j) = ∏ b, ∑ e, f b e := by
    simp only [char, ← prod_mul_distrib, Fintype.prod_sum]
    rfl
  rw [eq]
  simp_rw [localSum]
  split
  · next h => subst j; simp
  · next h =>
    obtain ⟨b,hb⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ b)
    exact ite_eq_right hb

def dot (u : WalshIdx k → Bool) (t : WalshIdx k) : ℤ :=
  ∑ i, sign (u i) * char t i

private theorem inv (u : WalshIdx k → Bool) (i : WalshIdx k) :
    ∑ t, dot u t * char t i = sign (u i) * (2:ℤ)^(2*k) := by
  simp only [dot, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, ortho]
  simp [mul_ite]

private theorem energy (u : WalshIdx k → Bool) :
    (∑ t, dot u t ^ 2) = ∑ _ : WalshIdx k, ((2:ℤ)^k)^2 := by
  calc
    _ = ∑ t, ∑ i, sign (u i) * (dot u t * char t i) := by
      refine sum_congr rfl fun t _ => ?_
      simp only [mul_left_comm (sign _) (dot u t), ← mul_sum, sq]
      rfl
    _ = _ := by
      rw [sum_comm]
      simp only [← mul_sum, inv]
      simp only [← mul_assoc, sign_sq, one_mul, ← pow_mul, Nat.mul_comm k 2]

private theorem find_dot (u : WalshIdx k → Bool) :
    ∃ t, ((2:ℤ)^k)^2 ≤ dot u t ^ 2 := by
  by_contra! h
  exact (energy u).not_lt (sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h i))

def render (a : WalshMsg k) (i : WalshIdx k) :=
  decide (sign a.2 * char a.1 i = -1)

private theorem render_sign (a : WalshMsg k) (i : WalshIdx k) :
    sign (render a i) = sign a.2 * char a.1 i := by
  have h : (sign a.2 * char a.1 i) ^ 2 = 1 := by
    rw [mul_pow, sq, sq (char a.1 i), sign_sq, char_sq, one_mul]
  have h' : sign a.2 * char a.1 i = 1 ∨ sign a.2 * char a.1 i = -1 := by
    exact sq_eq_one_iff.mp h
  unfold render
  rcases h' with h' | h' <;> rw [h'] <;> decide

theorem signed_dot (u : WalshIdx k → Bool) :
    ∃ a : WalshMsg k, (2:ℤ)^k ≤ ∑ i, sign (u i) * sign (render a i) := by
  obtain ⟨t,ht⟩ := find_dot u
  have h : (2:ℤ)^k ≤ dot u t ∨ (2:ℤ)^k ≤ -dot u t := by
    by_contra! h
    nlinarith only [ht, mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)]
  rcases h with h|h
  · refine ⟨(t,false), ?_⟩
    simpa only [render_sign, show sign false = 1 by rfl, one_mul, dot] using h
  · refine ⟨(t,true), ?_⟩
    simpa only [render_sign, show sign true = -1 by rfl, neg_one_mul, mul_neg, sum_neg_distrib,
      dot] using h

end Walsh
open Walsh

/-- The message consists of a Walsh row index and a sign bit. -/
def code (u : WalshIdx k → Bool) : WalshMsg k := (signed_dot u).choose

/-- The rejected center for this pair of messages. -/
def center (a b : WalshMsg k) (i : WalshIdx k) : Bool :=
  !(render a i ^^ render b i)

/-- The Hamming distance from the rejected center is at least the square
root of the length. Neither player's message depends on the other's input. -/
theorem code_far (u v : WalshIdx k → Bool) :
    2^k ≤ (univ.filter fun i => (u i ^^ v i) ≠ center (code u) (code v) i).card := by
  have point (x y a b : Bool) : sign x * sign a + sign y * sign b ≤
      (if (x ^^ y) ≠ !(a ^^ b) then (2:ℤ) else 0) := by
    cases x <;> cases y <;> cases a <;> cases b <;> norm_num [sign]
  have hu : (2:ℤ)^k ≤ ∑ i, sign (u i) * sign (render (code u) i) :=
    (signed_dot u).choose_spec
  have hv : (2:ℤ)^k ≤ ∑ i, sign (v i) * sign (render (code v) i) :=
    (signed_dot v).choose_spec
  have h : (2:ℤ)^k + 2^k ≤ ∑ i, if (u i ^^ v i) ≠ center (code u) (code v) i then (2:ℤ) else 0 := by
    refine (add_le_add hu hv).trans ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => point (u i) (v i) (render (code u) i) (render (code v) i)
  rw [← sum_filter, sum_const, nsmul_eq_mul] at h
  have bound : (2:ℤ)^k ≤ ((univ.filter fun i =>
      (u i ^^ v i) ≠ center (code u) (code v) i).card : ℤ) := by linarith only [h]
  exact_mod_cast bound

end AlgebraicCycle
