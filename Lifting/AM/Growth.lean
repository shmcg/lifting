/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.GrowthSharp
public import Lifting.AM.GrowthCoded
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Power laws for the soundness exponent

The integer bounds apply to h(t) = ⌊t^α⌋ for any real 0 < α < 2.
Rounding has no effect on the leading constant in the limsup.
-/

public section

namespace Cslib.Communication.Hierarchy.AM

open Filter

private theorem clog_bound (t : ℕ) (ht : (2:ℝ) ≤ t) :
    (Nat.clog 2 t : ℝ) ≤ 2 * Real.log t / Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2t : 1 ≤ Real.log t / Real.log 2 := by
    rw [le_div_iff₀ h2, one_mul]
    exact Real.log_le_log (by norm_num) ht
  rw [← Real.natCeil_logb_natCast, Nat.cast_ofNat, Real.logb]
  have he := Nat.ceil_lt_add_one (show 0 ≤ Real.log t / Real.log 2 by linarith)
  rw [mul_div_assoc]
  linarith

/-- Every positive power below two meets both growth conditions. -/
theorem power_window (α : ℝ) (hα : 0 < α) (h2 : α < 2) (c : ℕ) :
    ∀ᶠ t : ℕ in atTop, c * Nat.clog 2 t ≤ ⌊(t : ℝ)^α⌋₊ ∧ c * ⌊(t : ℝ)^α⌋₊ ≤ t^2 := by
  have hcast : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL := (isLittleO_log_rpow_atTop hα).bound
    (show 0 < Real.log 2 / (2*((c:ℝ)+1)) by positivity)
  filter_upwards [hcast.eventually (eventually_ge_atTop 2), hcast.eventually hL,
    ((tendsto_rpow_atTop (sub_pos.mpr h2)).comp hcast).eventually
      (eventually_ge_atTop (c:ℝ))] with t ht hl hu
  have hpt : 0 < (t:ℝ) := by linarith
  have hlog := Real.log_nonneg (show 1 ≤ (t:ℝ) by linarith)
  change (c:ℝ) ≤ (t:ℝ) ^ (2-α) at hu
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (Real.rpow_nonneg hpt.le _)] at hl
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_mul]
    calc
      _ ≤ ((c:ℝ)+1) * (2 * Real.log t / Real.log 2) :=
        mul_le_mul (by linarith) (clog_bound t ht) (by positivity) (by positivity)
      _ ≤ ((c:ℝ)+1) * (2 * (Real.log 2 / (2*((c:ℝ)+1)) * (t:ℝ)^α) / Real.log 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hl (by norm_num)) hp.le) (by positivity)
      _ = (t:ℝ)^α := by field_simp
  · rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (t:ℝ)^(2-α) * (t:ℝ)^α :=
        mul_le_mul hu (Nat.floor_le (by positivity)) (by positivity) (by positivity)
      _ = (t:ℝ)^2 := by rw [← Real.rpow_add hpt, sub_add_cancel, Real.rpow_ofNat]

/-- The inverse-input-length soundness exponent h(t)=t. -/
theorem linear_window (c : ℕ) :
    ∀ᶠ t : ℕ in atTop, c * Nat.clog 2 t ≤ t ∧ c * t ≤ t^2 := by
  simpa only [Real.rpow_one, Nat.floor_natCast] using
    power_window 1 (by norm_num) (by norm_num) c

/-- Transfer the integer squared bound to every leading constant below one. -/
theorem power_lower (A : ℕ → ℕ) (α : ℝ) (hα : 0 < α)
    (h : ∀ a b : ℕ, 0 < b → b < a → ∀ T : ℕ, ∃ t ≥ T, b*t^2*⌊(t:ℝ)^α⌋₊ ≤ a*(A t)^2)
    (η : ℝ) (hη : 0 < η) (hη' : η < 1) (T : ℕ) :
    ∃ t ≥ T, η * (t:ℝ)^(1 + α/2) ≤ A t := by
  obtain ⟨k, hk⟩ := exists_nat_gt (η / (1-η))
  have hk0 : 0 < (k:ℝ) := lt_trans (by positivity) hk
  have hfrac : η * ((k:ℝ)+1) ≤ k := by
    have h := (div_lt_iff₀ (sub_pos.mpr hη')).mp hk
    linarith
  have hg : Tendsto (fun t : ℕ => (t:ℝ)^α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg.eventually (eventually_ge_atTop ((k:ℝ)+1)))
  obtain ⟨t, ht, hb⟩ := h (k+1) k (by exact_mod_cast hk0) (by omega) (T+N+1)
  have htp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hlarge : (k:ℝ)+1 ≤ (t:ℝ)^α := hN t (by omega)
  have hround : k * (t:ℝ)^α ≤ ((k:ℝ)+1) * ⌊(t:ℝ)^α⌋₊ := by
    have hl := Nat.lt_floor_add_one ((t:ℝ)^α)
    nlinarith [mul_lt_mul_of_pos_left hl hk0]
  have hb' : (k:ℝ)*(t:ℝ)^2*⌊(t:ℝ)^α⌋₊ ≤ ((k:ℝ)+1)*(A t:ℝ)^2 := by
    exact_mod_cast hb
  have hpow : ((t:ℝ)^(1+α/2))^2 = (t:ℝ)^2 * (t:ℝ)^α := by
    rw [← Real.rpow_mul_natCast htp.le, Nat.cast_ofNat, show (1+α/2)*2 = 2+α by ring,
      Real.rpow_add htp, Real.rpow_ofNat]
  refine ⟨t, by omega, ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < ((k:ℝ)+1)^2 by positivity)
  calc
    _ = (η*((k:ℝ)+1))^2 * ((t:ℝ)^2 * (t:ℝ)^α) := by
      rw [mul_pow η, hpow]
      ring
    _ ≤ (k:ℝ)^2 * ((t:ℝ)^2 * (t:ℝ)^α) := by gcongr
    _ = ((k:ℝ) * (t:ℝ)^2) * ((k:ℝ) * (t:ℝ)^α) := by ring
    _ ≤ ((k:ℝ) * (t:ℝ)^2) * (((k:ℝ)+1) * ⌊(t:ℝ)^α⌋₊) :=
      mul_le_mul_of_nonneg_left hround (by positivity)
    _ = ((k:ℝ)+1) * ((k:ℝ)*(t:ℝ)^2*⌊(t:ℝ)^α⌋₊) := by ring
    _ ≤ ((k:ℝ)+1) * (((k:ℝ)+1)*(A t:ℝ)^2) :=
      mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = ((k:ℝ)+1)^2*(A t:ℝ)^2 := by ring

/-- Any vanishing soundness schedule rules out a uniform logarithmic cost.
The first argument of A is the log-width t, the second is the number of
bits u of soundness, i.e. the allowed error is 2^(-u). -/
theorem vanishing_soundness (A : ℕ → ℕ → ℕ)
    (lower : ∀ s : ℕ → ℕ, Tendsto s atTop atTop → (∀ᶠ t in atTop, s t ≤ t) →
      ∃ K : ℕ, 0 < K ∧ ∀ T : ℕ, ∃ t ≥ T, t^2*s t ≤ K*(A t (s t))^2)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (nhds 0)) (C T : ℕ) :
    ∃ t ≥ T, ∃ u : ℕ, δ t ≤ 1/(2:ℝ)^u ∧ C*t < A t u := by
  let P (t u : ℕ) := δ t ≤ 1/(2:ℝ)^u
  let s (t : ℕ) := Nat.findGreatest (P t) t
  have hs : Tendsto s atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop b,
      hδ.eventually (gt_mem_nhds (show 0 < 1/(2:ℝ)^b by positivity))] with t ht h
    exact Nat.le_findGreatest (P := P t) ht h.le
  have hsize : ∀ᶠ t in atTop, s t ≤ t :=
    Eventually.of_forall fun t => Nat.findGreatest_le _
  obtain ⟨K, _, hk⟩ := lower s hs hsize
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs.eventually (eventually_gt_atTop (K*C^2)))
  obtain ⟨t, ht, h⟩ := hk (T+N+1)
  have hbig : K*C^2 < s t := hN t (by omega)
  have hspos : s t ≠ 0 := by omega
  refine ⟨t, by omega, s t, Nat.findGreatest_of_ne_zero (P := P t) rfl hspos, ?_⟩
  by_contra! hle
  apply (Nat.mul_lt_mul_of_pos_left hbig (Nat.pow_pos (by omega : 0 < t) (n := 2))).not_ge
  exact h.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2)).trans_eq (by ring))

end Cslib.Communication.Hierarchy.AM
