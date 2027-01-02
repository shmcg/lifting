/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- Adapted for the standalone Lifting package.

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic

/-!
# Counting levels in powers of a complete binary tree

The level of a leaf is zero, and a tuple has weight equal to the sum of its levels.
The tree used in a rank witness needs a nonempty weight class
strictly below the root level with a rapidly decreasing upper tail. We obtain such
a level by maximizing a weighted tail count. This is an original finite argument.

## Main result

* `exists_level_count` gives a level and an exponential bound on the number of heavier tuples.
-/

public section

namespace Cslib.Communication.Lifting

open Finset

/-- At level `j` the vertices of a complete binary tree of height `H` have
horizontal indices from `0` to `2^(H-j)-1`, in left-to-right order. -/
abbrev Vertex (H : ℕ) := Σ j : Fin (H + 1), Fin (2 ^ (H - j.val))

/-- Height above the leaves. -/
@[expose] def level {H : ℕ} (x : Vertex H) : ℕ := x.1.val

/-- The weight of a tuple of vertices is the sum of their individual levels. -/
@[expose] def wt {ι : Type*} [Fintype ι] {H : ℕ} (x : ι → Vertex H) : ℕ := ∑ i, level (x i)

private theorem moment_level (H : ℕ) :
    ∑ v : Vertex H, (7 / 4 : ℝ) ^ level v ≤ 8 * (Fintype.card (Vertex H) : ℝ) := by
  have hle : 2 ^ H ≤ Fintype.card (Vertex H) := by
    rw [Fintype.card_sigma]
    simpa using single_le_sum (s := univ) (f := fun j : Fin (H + 1) =>
      Fintype.card (Fin (2 ^ (H - j.val)))) (fun _ _ => Nat.zero_le _) (mem_univ 0)
  have hgeom : ∑ j : Fin (H + 1), (7 / 8 : ℝ) ^ j.val ≤ 8 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (7 / 8 : ℝ) ^ i), range_eq_Ico]
    exact (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (by norm_num)
  calc
    _ = ∑ j : Fin (H + 1), (2 : ℝ) ^ H * (7 / 8 : ℝ) ^ j.val := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun j _ => ?_
      simp only [level, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_sub₀ _ (by norm_num) (Nat.le_of_lt_succ j.isLt), mul_assoc, ← inv_pow,
        ← mul_pow]
      norm_num
    _ = (∑ j : Fin (H + 1), (7 / 8 : ℝ) ^ j.val) * (2 : ℝ) ^ H := by
      rw [← mul_sum, mul_comm]
    _ ≤ _ := mul_le_mul hgeom (by exact_mod_cast hle) (by positivity) (by norm_num)

-- Both trees use a moment bound on one coordinate and the same maximizing tail.
private theorem moment_wt (ι : Type*) [Fintype ι] [DecidableEq ι] {V : Type} [Fintype V]
    (level : V → ℕ) {r C : ℝ} (hr : 0 < r)
    (hm : ∑ v, r ^ level v ≤ C * Fintype.card V) :
    ∑ x : ι → V, r ^ (∑ i, level (x i)) ≤
      C ^ Fintype.card ι * (Fintype.card (ι → V) : ℝ) := by
  have h := Fintype.prod_sum (fun _ : ι => fun v : V => r ^ level v)
  simp only [prod_const, card_univ, prod_pow_eq_pow_sum] at h
  rw [Fintype.card_fun, Nat.cast_pow, ← mul_pow, ← h]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hm _

private theorem tail_partition {X : Type*} [Fintype X] (f : X → ℕ) (K : ℕ) :
    #{x | K + 1 ≤ f x} + #{x | f x = K} = #{x | K ≤ f x} := by
  have h := card_filter_add_card_filter_not (s := {x | K ≤ f x}) (fun x => K + 1 ≤ f x)
  rw [filter_filter, filter_filter] at h
  convert h using 2 <;> congr 1 <;> ext x <;> simp <;> omega

-- The higher moment forces the maximum of the weighted tail below H.
private theorem exists_max_tail {X : Type*} [Fintype X] (f : X → ℕ) {H : ℕ}
    {q r : ℝ} (hq : 1 ≤ q) (hqr : q < r)
    (h : ∑ x, r ^ f x < (r / q) ^ H * Fintype.card X) :
    ∃ K < H, 0 < #{x | K ≤ f x} ∧ ∀ a : ℕ,
      (#{x | K + a ≤ f x} : ℝ) * q ^ a ≤ #{x | K ≤ f x} := by
  have hq₀ : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hr₀ := hq₀.trans hqr
  have hratio := (one_lt_div hq₀).mpr hqr
  let score (k : ℕ) := (#{x | k ≤ f x} : ℝ) * q ^ k
  have hzero : score 0 = Fintype.card X := by simp [score]
  have hfar (k : ℕ) (hk : H ≤ k) : score k < score 0 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : (0 : ℝ) ≤ (r / q) ^ k)
    calc
      _ = (#{x | k ≤ f x} : ℝ) * r ^ k := by
        unfold score
        rw [mul_assoc, ← mul_pow]
        rw [mul_div_cancel₀ _ hq₀.ne']
      _ ≤ ∑ x ∈ univ.filter (fun x => k ≤ f x), r ^ f x := by
        rw [← nsmul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun x hx =>
          pow_le_pow_right₀ (hq.trans hqr.le) (mem_filter.mp hx).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ < _ := h
      _ ≤ score 0 * (r / q) ^ k := by
        rw [hzero, mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hratio.le hk) (by positivity)
  obtain ⟨K, _, hmax⟩ :=
    exists_max_image (range (H + 1)) score ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  have h0 := hmax 0 (mem_range.mpr (Nat.succ_pos _))
  refine ⟨K, lt_of_not_ge fun hK => (hfar K hK).not_ge h0, ?_, fun a => ?_⟩
  · by_contra! hK
    have hz := (hfar H le_rfl).trans_le h0
    rw [show score K = 0 by simp [score, Nat.eq_zero_of_le_zero hK]] at hz
    exact (show 0 ≤ score H from by unfold score; positivity).not_gt hz
  have hb : score (K + a) ≤ score K := by
    rcases lt_or_ge (K + a) H with ha | ha
    · exact hmax _ (mem_range.mpr (Nat.lt_succ_of_lt ha))
    · exact (hfar _ ha).le.trans h0
  unfold score at hb
  rw [pow_add, mul_comm (_ ^ K) (_ ^ a), ← mul_assoc] at hb
  exact le_of_mul_le_mul_right hb (by positivity)

/-- Some complete binary tree admits a nonempty tuple level `K` below its height,
with at most `3 * (2/3)^a` times as many tuples at weight at least `K+a` as at `K`.
Clearing denominators makes the estimate directly usable for comparing matrix ranks. -/
theorem exists_level_count (ι : Type*) [Fintype ι] [DecidableEq ι] (a : ℕ) :
    ∃ H K : ℕ, K < H ∧ 0 < #{x : ι → Vertex H | wt x = K} ∧
      #{x : ι → Vertex H | K + a ≤ wt x} * 3 ^ a ≤
        #{x : ι → Vertex H | wt x = K} * 2 ^ a * 3 := by
  obtain ⟨H, hH⟩ := pow_unbounded_of_one_lt ((8 : ℝ) ^ Fintype.card ι)
    (by norm_num : (1 : ℝ) < (7 / 4) / (3 / 2))
  let : Nonempty (Vertex H) := ⟨⟨0, ⟨0, by positivity⟩⟩⟩
  have hc : 0 < Fintype.card (ι → Vertex H) := Fintype.card_pos
  obtain ⟨K, hK, hpos, htail⟩ := exists_max_tail (fun x : ι → Vertex H => wt x)
    (by norm_num : (1 : ℝ) ≤ 3/2) (by norm_num : (3 : ℝ)/2 < 7/4)
    ((moment_wt ι level (by norm_num) (moment_level H)).trans_lt
      (mul_lt_mul_of_pos_right hH (by positivity)))
  have hmax (t : ℕ) : #{x : ι → Vertex H | K + t ≤ wt x} * 3 ^ t ≤
      #{x : ι → Vertex H | K ≤ wt x} * 2 ^ t := by
    have h := htail t
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h
    exact_mod_cast h
  have hadd := tail_partition (wt (ι := ι) (H := H)) K
  have hle : #{x : ι → Vertex H | K ≤ wt x} ≤ #{x : ι → Vertex H | wt x = K} * 3 := by
    have h1 := hmax 1
    rw [pow_one, pow_one] at h1
    omega
  refine ⟨H, K, hK, ?_, (hmax a).trans ?_⟩
  · omega
  · rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ hle

end Cslib.Communication.Lifting
