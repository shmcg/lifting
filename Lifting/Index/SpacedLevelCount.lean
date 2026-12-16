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
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic

/-!
# Counting levels in powers of a tree branching every fourth level

The level of a leaf is zero, and a tuple has weight equal to the sum of its levels.
The tree used in a rank witness needs a nonempty weight class
strictly below the root level with a rapidly decreasing upper tail. We obtain such
a level by maximizing a weighted tail count. This is an original finite argument.

## Main result

* `exists_level_count` gives a level and an exponential bound on the number of heavier tuples.
-/

public section

namespace Cslib.Communication.Lifting.Spaced

open Finset

/-- At level `j` the vertices of a tree branching every fourth level of height `H` have
horizontal indices from `0` to `2^(H-⌈j/4⌉)-1`, in left-to-right order. -/
abbrev Vertex (H : ℕ) := Σ j : Fin (H + 1), Fin (2 ^ (H - (j.val + 3) / 4))

/-- Height above the leaves. -/
@[expose] def level {H : ℕ} (x : Vertex H) : ℕ := x.1.val

/-- The weight of a tuple of vertices is the sum of their individual levels. -/
@[expose] def wt {ι : Type*} [Fintype ι] {H : ℕ} (x : ι → Vertex H) : ℕ := ∑ i, level (x i)

private theorem moment_level {r b : ℝ} (hr : 1 ≤ r) (hrb : r < b) (hb : b ^ 4 = 2)
    (H : ℕ) :
    ∑ v : Vertex H, r ^ level v ≤ 1 / (1 - r / b) * (Fintype.card (Vertex H) : ℝ) := by
  have hr₀ : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hb₀ : 0 < b := hr₀.trans hrb
  have hlt : r / b < 1 := (div_lt_one hb₀).mpr hrb
  have hpos := sub_pos.mpr hlt
  have hle : 2 ^ H ≤ Fintype.card (Vertex H) := by
    rw [Fintype.card_sigma]
    simpa using single_le_sum (s := univ) (f := fun j : Fin (H + 1) =>
      Fintype.card (Fin (2 ^ (H - (j.val + 3) / 4)))) (fun _ _ => Nat.zero_le _) (mem_univ 0)
  have hgeom : ∑ j : Fin (H + 1), (r / b) ^ j.val ≤ 1 / (1 - r / b) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (r / b) ^ i), range_eq_Ico]
    simpa only [pow_zero] using geom_sum_Ico_le_of_lt_one (m := 0) (n := H + 1) (by positivity) hlt
  calc
    _ ≤ ∑ j : Fin (H + 1), (2 : ℝ) ^ H * (r / b) ^ j.val := by
      rw [Fintype.sum_sigma]
      refine sum_le_sum fun j _ => ?_
      simp only [level, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      let k := (j.val + 3) / 4
      have hk : k ≤ H := by unfold k; omega
      have h : r ^ j.val ≤ 2 ^ k * (r / b) ^ j.val := by
        rw [← div_le_iff₀ (by positivity), ← div_pow]
        rw [div_div_cancel₀ hr₀.ne']
        calc
          _ ≤ b ^ (4 * k) := pow_le_pow_right₀ (hr.trans hrb.le) (by unfold k; omega)
          _ = 2 ^ k := by rw [pow_mul, hb]
      apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 : ℝ) ^ (H - k))).trans
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
    _ = (∑ j : Fin (H + 1), (r / b) ^ j.val) * (2 : ℝ) ^ H := by
      rw [← mul_sum, mul_comm]
    _ ≤ _ := mul_le_mul hgeom (by exact_mod_cast hle) (by positivity) (by positivity)

private theorem moment_wt (ι : Type*) [Fintype ι] [DecidableEq ι] {r b : ℝ}
    (hr : 1 ≤ r) (hrb : r < b) (hb : b ^ 4 = 2) (H : ℕ) :
    ∑ x : ι → Vertex H, r ^ wt x ≤
      (1 / (1 - r / b)) ^ Fintype.card ι * (Fintype.card (ι → Vertex H) : ℝ) := by
  have hr₀ : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have h := Fintype.prod_sum (fun _ : ι => fun v : Vertex H => r ^ level v)
  simp only [prod_const, card_univ, prod_pow_eq_pow_sum] at h
  unfold wt
  rw [Fintype.card_fun, Nat.cast_pow, ← mul_pow, ← h]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (moment_level hr hrb hb H) _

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

-- An explicit perturbation of the fourth root of two. The loss is bounded
-- independently of the requested offset, even though the height depends on it.
private theorem exists_weight (a : ℕ) :
    ∃ q r b : ℝ, 8 / 7 ≤ q ∧ q < r ∧ r < b ∧ b ^ 4 = 2 ∧
      15 / 16 * 2 ^ a ≤ q ^ (4 * a) := by
  let b := Real.sqrt (Real.sqrt 2)
  have hb : b ^ 4 = 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul]
    exact (congrArg (fun x : ℝ => x ^ 2) (Real.sq_sqrt (Real.sqrt_nonneg 2))).trans
      (Real.sq_sqrt (by norm_num))
  have hb₀ : 0 < b := by unfold b; positivity
  have hb₁ : 7 / 6 ≤ b := by
    apply (pow_le_pow_iff_left₀ (by norm_num) hb₀.le (by decide : 4 ≠ 0)).mp
    rw [hb]
    norm_num
  let δ := 1 / (64 * ((a : ℝ) + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 / 64 := by
    unfold δ
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) a]
  let q := b * (1 + -δ)
  have hq : 8 / 7 ≤ q := by
    refine le_trans ?_ (mul_le_mul hb₁ (show 63 / 64 ≤ 1 + -δ by linarith) (by norm_num) hb₀.le)
    norm_num
  have hqb : q < b := mul_lt_of_lt_one_right hb₀ (by linarith)
  refine ⟨q, (q + b) / 2, b, hq, by linarith, by linarith, hb, ?_⟩
  have ht : 15 / 16 ≤ (1 + -δ) ^ (4 * a) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ -δ) (4 * a))
    have h := mul_div_cancel₀ (1 : ℝ) (by positivity : 64 * ((a : ℝ) + 1) ≠ 0)
    change 64 * ((a : ℝ) + 1) * δ = 1 at h
    push_cast
    linarith only [h, hδ]
  unfold q
  rw [mul_pow, pow_mul b, hb, mul_comm]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

/-- Some tree branching every fourth level admits a nonempty tuple level below its
height with at most `9 / 2^a` times as many tuples at weight at least `K+4a` as at `K`. -/
theorem exists_level_count (ι : Type*) [Fintype ι] [DecidableEq ι] (a : ℕ) :
    ∃ H K : ℕ, K < H ∧ 0 < #{x : ι → Vertex H | wt x = K} ∧
      #{x : ι → Vertex H | K + 4 * a ≤ wt x} * 2 ^ a ≤
        #{x : ι → Vertex H | wt x = K} * 9 := by
  obtain ⟨q, r, b, hq, hqr, hrb, hb, hpow⟩ := exists_weight a
  have hq₁ : 1 ≤ q := le_trans (by norm_num) hq
  have hq₀ := zero_lt_one.trans_le hq₁
  obtain ⟨H, hH⟩ := pow_unbounded_of_one_lt ((1 / (1 - r / b)) ^ Fintype.card ι)
    ((one_lt_div hq₀).mpr hqr)
  let : Nonempty (Vertex H) := ⟨⟨0, ⟨0, by positivity⟩⟩⟩
  have hc : 0 < Fintype.card (ι → Vertex H) := Fintype.card_pos
  obtain ⟨K, hK, hpos, hmax⟩ := exists_max_tail (fun x : ι → Vertex H => wt x) hq₁ hqr
    ((moment_wt ι (hq₁.trans hqr.le) hrb hb H).trans_lt (mul_lt_mul_of_pos_right hH (by positivity)))
  have hadd : #{x : ι → Vertex H | K + 1 ≤ wt x} + #{x : ι → Vertex H | wt x = K} =
      #{x : ι → Vertex H | K ≤ wt x} := by
    have h := card_filter_add_card_filter_not (s := {x : ι → Vertex H | K ≤ wt x})
      (fun x => K + 1 ≤ wt x)
    rw [filter_filter, filter_filter] at h
    convert h using 2 <;> congr 1 <;> ext x <;> simp <;> omega
  have hle : (#{x : ι → Vertex H | K ≤ wt x} : ℝ) ≤
      (#{x : ι → Vertex H | wt x = K} : ℝ) * 8 := by
    have h1 := hmax 1
    rw [pow_one] at h1
    have h2 := (mul_le_mul_of_nonneg_left hq
      (by positivity : (0 : ℝ) ≤ #{x : ι → Vertex H | K + 1 ≤ wt x})).trans h1
    have hadd' := congrArg (Nat.cast : ℕ → ℝ) hadd
    rw [Nat.cast_add] at hadd'
    linarith only [h2, hadd']
  refine ⟨H, K, hK, ?_, ?_⟩
  · by_contra! hz
    have hp : (0 : ℝ) < #{x : ι → Vertex H | K ≤ wt x} := by exact_mod_cast hpos
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, zero_mul] at hle
    exact hp.not_ge hle
  · have h2 := (mul_le_mul_of_nonneg_left hpow
      (by positivity : (0 : ℝ) ≤ #{x : ι → Vertex H | K + 4 * a ≤ wt x})).trans
        ((hmax (4 * a)).trans hle)
    have h3 : (#{x : ι → Vertex H | K + 4 * a ≤ wt x} : ℝ) * 2 ^ a ≤
        (#{x : ι → Vertex H | wt x = K} : ℝ) * 9 := by
      linarith only [h2, show (0 : ℝ) ≤ #{x : ι → Vertex H | wt x = K} by positivity]
    exact_mod_cast h3

end Cslib.Communication.Lifting.Spaced
