/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# From Euclidean rectangle prices to Walsh rigidity

This is the numerical and matrix argument of Josh Alman's
*The Walsh–Hadamard Transform is Razborov Rigid*, Theorem 1.1.
The external geometric input is stated explicitly as `HasRectanglePrices`.
The price at a pair of side lengths is the logarithmic price of the tensor
with entries `M x y` at indices `(x,y,x,y)`, over the algebraic closure of
the field with three elements. The rank and support endpoints are unchanged
by extending scalars.
-/

@[expose] public section

namespace Cslib.Communication.Hierarchy

/-- The matrices tested by the four-site price at input length `m`. -/
abbrev WalshMatrix (m : ℕ) := Matrix (Word m) (Word m) (ZMod 3)

/-- The specialization of the geometric input to rectangular placements.
See OpenAI, *The logarithmic exponent of finite Fourier transforms*,
Theorems 2.1–2.2, and Alman, Geometric input 2.1 and equations (6)–(7).

One may set the logarithmic price of the zero matrix to zero. The displayed
triangle inequality still holds with this convention since the nonzero
spectral values are at least one. -/
structure RectanglePrice (m : ℕ) where
  /-- The arguments are a matrix, the height and the width. -/
  price : WalshMatrix m → ℝ → ℝ → ℝ
  /-- Collapse the height. -/
  rank_endpoint : ∀ A W, 0 ≤ W → price A 0 W = W * Real.logb 2 A.rank
  /-- Collapse the width. -/
  support_endpoint : ∀ A L, 0 ≤ L → price A L 0 = L * Real.logb 2 (errors A 0)
  /-- Sublinearity in the placement. -/
  split : ∀ A L W L' W', 0 ≤ L → 0 ≤ W → 0 ≤ L' → 0 ≤ W' →
    price A (L + L') (W + W') ≤ price A L W + price A L' W'
  /-- Copying both labels to the center gives the universal bound. -/
  upper : ∀ A L W, 0 ≤ L → 0 ≤ W →
    price A L W ≤ (L + Real.sqrt (L ^ 2 + W ^ 2)) * m
  /-- A character table attains the bound. -/
  walsh : ∀ L W, 0 ≤ L → 0 ≤ W →
    price (sign (ip m)) L W = (L + Real.sqrt (L ^ 2 + W ^ 2)) * m
  /-- Subadditivity of the spectral value at a fixed placement. -/
  triangle : ∀ A B L W, 0 < L → 0 < W →
    (2 : ℝ) ^ (price (A + B) L W / (L + W)) ≤
      (2 : ℝ) ^ (price A L W / (L + W)) + (2 : ℝ) ^ (price B L W / (L + W))

/-- Only this input from tensor geometry is required. -/
def HasRectanglePrices : Prop := ∀ m : ℕ, 16 ≤ m → Nonempty (RectanglePrice m)

namespace RectanglePrice

variable {m : ℕ}

/-- In logarithmic units, combining two summands costs at most a semiperimeter. -/
private theorem combine (P : RectanglePrice m) (A B : WalshMatrix m)
    {L W T : ℝ} (hL : 0 < L) (hW : 0 < W)
    (hA : P.price A L W ≤ T) (hB : P.price B L W ≤ T) :
    P.price (A + B) L W ≤ T + (L + W) := by
  have h := add_pos hL hW
  have bound {p : ℝ} (hp : p ≤ T) :
      (2 : ℝ) ^ (p / (L + W)) ≤ (2 : ℝ) ^ (T / (L + W)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right hp h.le)
  have hsum := (P.triangle A B L W hL hW).trans (add_le_add (bound hA) (bound hB))
  by_contra! hbad
  have hexp := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num)
    (div_lt_div_of_pos_right hbad h)
  rw [← div_add_one h.ne', Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one] at hexp
  linarith only [hexp, hsum]

private theorem logb_bound {a r : ℕ} (h : a ≤ 2 ^ r) : Real.logb 2 a ≤ (r : ℝ) := by
  by_cases ha : a = 0
  · simp [ha]
  have h' : (a : ℝ) ≤ 2 ^ r := by exact_mod_cast h
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h'
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog

private theorem word_square (m : ℕ) : Fintype.card (Word m × Word m) = 2 ^ (m + m) := by
  simp [Word, pow_add]

private theorem logb_sparse (hm : 16 ≤ m) {Z : WalshMatrix m}
    (hZ : 2 ^ 32 * errors Z 0 ≤ Fintype.card (Word m × Word m)) :
    Real.logb 2 (errors Z 0) ≤ 2 * (m : ℝ) - 32 := by
  rw [word_square, show m + m = 32 + (m + m - 32) by omega, pow_add] at hZ
  have hlog := logb_bound (Nat.le_of_mul_le_mul_left hZ (by positivity))
  rw [Nat.cast_sub (by omega), Nat.cast_add] at hlog
  norm_num at hlog
  linarith only [hlog]

/-- Split the placement on the rank and support axes for the low rank part. -/
private theorem lowRank (P : RectanglePrice m) (B : WalshMatrix m)
    {L : ℝ} (hL : 1 ≤ L) (hr : Real.logb 2 B.rank ≤ 4 * L) :
    P.price B L 1 ≤ 2 * L * m + 4 * L := by
  have h0 : 0 ≤ L := by linarith
  have hsplit := P.split B L 0 0 1 h0 le_rfl le_rfl zero_le_one
  rw [add_zero, zero_add, P.support_endpoint _ _ h0, P.rank_endpoint _ _ zero_le_one] at hsplit
  have hcard : errors B 0 ≤ 2 ^ (m + m) := by
    rw [← word_square]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)
  have hh := logb_bound hcard
  rw [Nat.cast_add] at hh
  linarith only [hsplit, mul_le_mul_of_nonneg_left hh h0, hr]

/-- Charge half the height to the support and keep the whole width in
the remaining rectangle. -/
private theorem sparse (P : RectanglePrice m) (hm : 16 ≤ m) (Z : WalshMatrix m)
    (hZ : 2 ^ 32 * errors Z 0 ≤ Fintype.card (Word m × Word m))
    {L : ℝ} (hL : 1 ≤ L) (hmL : (m : ℝ) = 16 * L ^ 2) :
    P.price Z L 1 ≤ 2 * L * m := by
  have h0 : 0 ≤ L / 2 := by linarith
  have hsplit := P.split Z (L/2) 0 (L/2) 1 h0 le_rfl h0 zero_le_one
  rw [add_halves, zero_add, P.support_endpoint _ _ h0] at hsplit
  let u := Real.sqrt ((L/2)^2 + 1^2)
  have hu : u ^ 2 = (L/2)^2 + 1^2 := Real.sq_sqrt (by positivity)
  have haux : L * (u - L/2) ≤ 1 := by
    linarith only [hu, sq_nonneg (u - L/2)]
  have hscale : (m : ℝ) * (u - L/2) ≤ 16 * L := by
    rw [hmL]
    linarith only [mul_le_mul_of_nonneg_left haux (by linarith : 0 ≤ 16 * L)]
  have hupper : P.price Z (L/2) 1 ≤ (L/2 + u) * m := P.upper _ _ _ h0 zero_le_one
  linarith only [hsplit, hscale, hupper, mul_le_mul_of_nonneg_left (logb_sparse hm hZ) h0]

/-- At the same placement the Walsh price exceeds both bounds by more
than the cost of combining two summands. -/
private theorem walsh_gap (P : RectanglePrice m)
    {L : ℝ} (hL : 1 ≤ L) (hmL : (m : ℝ) = 16 * L ^ 2) :
    2 * L * m + 4 * L + (L + 1) < P.price (sign (ip m)) L 1 := by
  have hpos : 0 < L := by linarith
  let u := Real.sqrt (L ^ 2 + 1 ^ 2)
  have hu : u ^ 2 = L ^ 2 + 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hu' : u < 3 * L / 2 := by
    apply (Real.sqrt_lt' (by positivity)).2
    nlinarith
  have hgap : 6 * L < (u - L) * m := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ u + L from add_nonneg (Real.sqrt_nonneg _) hpos.le)
    rw [hmL]
    linarith only [mul_lt_mul_of_pos_left hu' hpos, mul_pos hpos hpos,
      congrArg (fun z : ℝ => L ^ 2 * z) hu]
  rw [P.walsh _ _ hpos.le zero_le_one]
  change 2 * L * m + 4 * L + (L + 1) < (L + u) * m
  linarith only [hgap, hL]

/-- Alman's Theorem 1.1. Changing at most a `2⁻³²` fraction of the entries
of the Walsh matrix leaves its rank strictly above `2 ^ √m`. -/
theorem rank_gt (P : RectanglePrice m) (hm : 16 ≤ m)
    (B : WalshMatrix m)
    (herr : 2 ^ 32 * errors (sign (ip m)) B ≤ Fintype.card (Word m × Word m)) :
    (2 : ℝ) ^ Real.sqrt m < B.rank := by
  by_contra! hr
  let L := Real.sqrt m / 4
  have hL : 1 ≤ L := by
    have hm' : (4 : ℝ) ^ 2 ≤ m := by norm_num; exact_mod_cast hm
    have hs := (Real.le_sqrt (by norm_num) (by positivity)).2 hm'
    unfold L
    linarith
  have hmL : (m : ℝ) = 16 * L ^ 2 := by
    unfold L
    linarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)]
  have hrL : Real.logb 2 B.rank ≤ 4 * L := by
    by_cases hr0 : B.rank = 0
    · rw [hr0, Nat.cast_zero, Real.logb_zero]
      linarith only [hL]
    rw [show 4 * L = Real.sqrt m by unfold L; ring]
    exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).2 hr
  let Z := sign (ip m) - B
  have hz : errors Z 0 = errors (sign (ip m)) B := by
    simp [Z, errors, Matrix.sub_apply, sub_ne_zero]
  have hs := P.sparse hm Z (by rwa [hz]) hL hmL
  have hsum := P.combine B Z (by linarith : 0 < L) zero_lt_one
    (P.lowRank B hL hrL) (by linarith only [hs, hL])
  rw [show B + Z = sign (ip m) from add_sub_cancel _ _] at hsum
  exact (P.walsh_gap hL hmL).not_ge hsum

/-- Alman's threshold in integer exponent form. -/
theorem rigidity (P : RectanglePrice m) (hm : 16 ≤ m)
    (B : WalshMatrix m) (r : ℕ)
    (herr : 2 ^ 32 * errors (sign (ip m)) B ≤ Fintype.card (Word m × Word m))
    (hrank : B.rank ≤ 2 ^ r) : m < r ^ 2 := by
  by_contra! hr
  have hr' : (r : ℝ) ^ 2 ≤ m := by exact_mod_cast hr
  have hs := (Real.le_sqrt (by positivity) (by positivity)).2 hr'
  apply (P.rank_gt hm B herr).not_ge
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs)
  rw [Real.rpow_natCast]
  exact_mod_cast hrank

end RectanglePrice

/-- Transfer the geometric input to the rigidity hypothesis used by the hierarchy proof. -/
theorem walshRigidity_of_prices (prices : HasRectanglePrices) : WalshRigidity := by
  refine ⟨1, le_rfl, ?_⟩
  intro m hm B r herr hrank
  obtain ⟨P⟩ := prices m hm
  rw [one_mul]
  exact (P.rigidity hm B r herr hrank).le.trans (Nat.pow_le_pow_left (by omega) _)

end Cslib.Communication.Hierarchy
