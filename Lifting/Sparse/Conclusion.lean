import Lifting.Sparse.Shift

/-!
# Sparse approximation and a shifted sparse certificate

Both conclusions at a single cutoff use the same integer support bound.
The constants entering the root budget and the initial approximation
are independent of the number of coordinates.
-/

noncomputable section
namespace Arbitrary.Sparse
open Finset
open scoped BigOperators
open Balanced (Word fourier)
open Balanced.Positive (cutFourier)

def supportSize (c : ℝ) (d : ℕ) : ℕ :=
  1 + ⌈(9:ℝ)^d * Real.exp (c * d)⌉₊

def SparseConclusion {n : ℕ} (d : ℕ) (f : Word n → ℝ) (C c L : ℝ) : Prop :=
  (∃ q', SparseSOS (d+1) (supportSize c d) q' ∧
     (∑ s, |fourier (fun z => f z - q' z) s|) ≤ 2*C * Real.exp (-c*d) * L) ∧
  SparseSOS (d+1) (supportSize c d)
    (fun z => cutFourier (2*d) f z + 2*C * Real.exp (-c*d) * L)

lemma supportSize_ge_two (c : ℝ) (d : ℕ) : 2 ≤ supportSize c d := by
  have h : 0 < ⌈(9:ℝ)^d * Real.exp (c * d)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  unfold supportSize
  omega

lemma supportSize_lower {c : ℝ} (hc : 0 < c) (d : ℕ) :
    1 + 9^d ≤ supportSize c d := by
  unfold supportSize
  apply Nat.add_le_add_left
  have h : (1:ℝ) ≤ Real.exp (c*d) := Real.one_le_exp_iff.mpr (by positivity)
  have h' : (9:ℝ)^d ≤ ↑⌈(9:ℝ)^d * Real.exp (c*d)⌉₊ := by
    calc
      _ = (9:ℝ)^d * 1 := by rw [mul_one]
      _ ≤ (9:ℝ)^d * Real.exp (c*d) := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ _ := Nat.le_ceil _
  exact_mod_cast h'

lemma supportSize_bound (c : ℝ) (d : ℕ) :
    ((supportSize c d : ℕ) : ℝ) < 2 + 9^d * Real.exp (c * d) := by
  unfold supportSize
  rw [Nat.cast_add, Nat.cast_one]
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ (9:ℝ)^d * Real.exp (c * d))
  linarith

lemma support_shift_le (d : ℕ) {C c L : ℝ} (hC : 0 < C) (hL : 0 ≤ L) :
    C * 9^d * L / ((supportSize c d:ℝ) - 1) ≤ C * Real.exp (-c*d) * L := by
  have hm : (9:ℝ)^d * Real.exp (c*d) ≤ (supportSize c d:ℝ) - 1 := by
    unfold supportSize
    rw [Nat.cast_add, Nat.cast_one, add_comm, add_sub_cancel_right]
    exact Nat.le_ceil _
  have hpos : 0 < (supportSize c d:ℝ) - 1 := lt_of_lt_of_le (by positivity) hm
  apply (div_le_iff₀ hpos).mpr
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ C * Real.exp (-c*d) * L))
  rw [neg_mul, Real.exp_neg]
  field_simp

/-- Sparse recovery and the exact sparse shifted truncation at the same
cutoff and with the same constant. -/
theorem sparse_of_budget {d n : ℕ} {q f : Word n → ℝ} {C c L : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hL : 0 ≤ L)
    (hq : Budget (d+1) q (C * 9^d * L))
    (he : (∑ s, |fourier (fun z => f z - q z) s|) ≤ C * Real.exp (-c*d) * L) :
    SparseConclusion d f C c L := by
  have hm : 2 ≤ supportSize c d := by
    have hp : 0 < (9:ℕ)^d := by positivity
    have h := supportSize_lower hc d
    omega
  have hs : C * Real.exp (-c*d) * L + C * 9^d * L / ((supportSize c d:ℝ) - 1) ≤
      2*C * Real.exp (-c*d) * L := by
    linarith only [support_shift_le (c := c) d hC hL]
  constructor
  · obtain ⟨p,hp,he'⟩ := sparsify_error (Nat.succ_pos _) hm hq he
    exact ⟨p, hp, he'.trans hs⟩
  · have h := shifted_cut hm hq he
    have hconst := SparseSOS.const (n := n) (Nat.succ_pos d)
      (show 1 ≤ supportSize c d by omega) (sub_nonneg.mpr hs)
    convert h.add hconst using 1
    funext z
    ring

end Arbitrary.Sparse
