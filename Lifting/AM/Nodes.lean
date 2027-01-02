/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Quadratic interpolation nodes

Centered finite differences annihilate powers of degree below twice D.
Dividing their coefficients by 1 minus the squared node gives interpolation
at one on a quadratic grid. All the weight away from the center is small.
-/

@[expose] public section
namespace Cslib.Communication.Hierarchy.AM

open Finset
noncomputable section
namespace Nodes

def w (n i : ℕ) : ℝ := (-1)^i * (n.choose i : ℝ)

private theorem finite_diff {n k : ℕ} (hk : k < n) (z : ℝ) :
    ∑ i ∈ range (n+1), w n i * ((i:ℝ) + z)^k = 0 := by
  induction k generalizing n z with
  | zero =>
    have h := add_pow (-1:ℝ) 1 n
    rw [show (-1:ℝ)+1 = 0 by norm_num, zero_pow hk.ne'] at h
    simpa [w] using h.symm
  | succ k ih =>
    obtain _|n := n
    · omega
    have h := ih (n := n) (by omega) (1+z)
    have hh := ih (n := n+1) (by omega) z
    have heq : ∑ i ∈ range (n+1+1), w (n+1) i * (i:ℝ) * ((i:ℝ) + z)^k = 0 := by
      rw [sum_range_succ', Nat.cast_zero, mul_zero, zero_mul, add_zero]
      calc
        _ = (-(n+1 : ℝ)) * ∑ i ∈ range (n+1), w n i * ((i:ℝ) + (1+z))^k := by
          rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          have he : ((n+1).choose (i+1) : ℝ) * ((i:ℝ)+1) =
              ((n:ℝ)+1) * (n.choose i : ℝ) := by
            exact_mod_cast (Nat.add_one_mul_choose_eq n i).symm
          unfold w
          rw [Nat.cast_add_one, mul_assoc ((-1:ℝ) ^ (i+1)), he, pow_succ, add_assoc]
          ring
        _ = 0 := by rw [h, mul_zero]
    calc
      _ = (∑ i ∈ range (n+1+1), w (n+1) i * (i:ℝ) * ((i:ℝ) + z)^k) +
          z * (∑ i ∈ range (n+1+1), w (n+1) i * ((i:ℝ) + z)^k) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [heq, hh, mul_zero, add_zero]

def node (C D i : ℕ) := C * (i - D + (D-i))^2

theorem node_cast (C D i : ℕ) : (node C D i : ℝ) = (C:ℝ) * ((i:ℝ) + -(D:ℝ))^2 := by
  unfold node
  push_cast
  rcases le_total D i with h|h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, add_zero, Nat.cast_sub h, sub_eq_add_neg]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_add, Nat.cast_sub h]
    ring

def coeff (C D i : ℕ) : ℝ := (w (2*D) i / w (2*D) D) / (1 - (node C D i:ℝ))

private theorem abs_w (n i : ℕ) : |w n i| = (n.choose i : ℝ) := by
  simp [w]

private theorem center_ne (D : ℕ) : w (2*D) D ≠ 0 := by
  have hp : 0 < |w (2*D) D| := by
    rw [abs_w]
    exact_mod_cast Nat.choose_pos (by omega : D ≤ 2*D)
  exact abs_pos.mp hp

@[simp] theorem coeff_center (C D : ℕ) : coeff C D D = 1 := by
  simp [coeff, div_self (center_ne D), node]

private theorem node_large {C D i : ℕ} (h : i ≠ D) : C ≤ node C D i :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))

theorem reproduce {C : ℕ} (hC : 2 ≤ C) (D k : ℕ) (hk : k ≤ D) :
    ∑ i ∈ range (2*D+1), coeff C D i * (node C D i:ℝ)^k =
      ∑ i ∈ range (2*D+1), coeff C D i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have diff := finite_diff (by omega : 2*k < 2*D) (-(D:ℝ))
    rw [← ih (by omega), ← sub_eq_zero, ← sum_sub_distrib]
    calc
      _ = (-((C:ℝ)^k) / w (2*D) D) *
          ∑ i ∈ range (2*D+1), w (2*D) i * ((i:ℝ) + -(D:ℝ))^(2*k) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        have hn : 1 - (node C D i:ℝ) ≠ 0 := by
          by_cases h : i = D
          · simp [h, node]
          have hl : (1:ℝ) < node C D i := by
            exact_mod_cast (show 1 < node C D i from lt_of_lt_of_le hC (node_large h))
          linarith
        have hb : coeff C D i * (1 - (node C D i:ℝ)) = w (2*D) i / w (2*D) D :=
          div_mul_cancel₀ _ hn
        calc
          _ = -(coeff C D i * (1 - (node C D i:ℝ))) * (node C D i:ℝ)^k := by ring
          _ = _ := by rw [hb, node_cast, mul_pow, pow_mul]; ring
      _ = 0 := by rw [diff, mul_zero]

private theorem choose_step (m j : ℕ) :
    ((m.choose (j+1) : ℕ) : ℝ) * ((j:ℝ)+1) = (m.choose j : ℝ) * ((m:ℝ)-j) := by
  by_cases h : j ≤ m
  · rw [← Nat.cast_sub h]
    exact_mod_cast Nat.choose_succ_right_eq m j
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < j+1),
      Nat.choose_eq_zero_of_lt (by omega : m < j)]
    simp

/-- If the power moments through degree d agree with mass t at one, then the
same holds for each product of a power and a binomial of total degree at most d. -/
theorem weighted_choose {I : Type} [Fintype I] (u : I → ℕ) (b : I → ℝ)
    {d : ℕ} {t : ℝ} (hm : ∀ k : ℕ, k ≤ d → ∑ i, b i * (u i:ℝ)^k = t)
    (j k : ℕ) (hjk : j+k ≤ d) :
    ∑ i, b i * (u i:ℝ)^k * (Nat.choose (u i) j : ℝ) = t * (Nat.choose 1 j : ℝ) := by
  induction j generalizing k with
  | zero => simpa using hm k (by omega)
  | succ j ih =>
    apply mul_right_cancel₀ (by positivity : ((j:ℝ)+1) ≠ 0)
    rw [sum_mul, mul_assoc t, choose_step]
    calc
      _ = ∑ i, (b i * (u i:ℝ)^(k+1) * (Nat.choose (u i) j : ℝ) -
          b i * (u i:ℝ)^k * (Nat.choose (u i) j : ℝ) * j) := by
        apply sum_congr rfl
        intro i _
        rw [mul_assoc, choose_step]
        ring
      _ = _ := by
        rw [sum_sub_distrib, ← sum_mul, ih (k+1) (by omega), ih k (by omega), Nat.cast_one]
        ring

private def tail (n i : ℕ) : ℝ := 1 / (48 * (n:ℝ) * (i+1))

private theorem off_bound {n : ℕ} (hn : 1 ≤ n) (D i j : ℕ)
    (hi : i - D + (D-i) = j+1) :
    |coeff (100*n) D i| ≤ tail n j - tail n (j+1) := by
  have he : (node (100*n) D i:ℝ) = 100*(n:ℝ)*((j:ℝ)+1)^2 := by
    unfold node
    rw [hi]
    push_cast
    rfl
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hc : 0 < |w (2*D) D| := abs_pos.mpr (center_ne D)
  have hw : |w (2*D) i| / |w (2*D) D| ≤ 1 := by
    rw [div_le_iff₀ hc, one_mul, abs_w, abs_w]
    have h := Nat.choose_le_middle i (2*D)
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
    exact_mod_cast h
  have hbig : 1 ≤ (n:ℝ)*((j:ℝ)+1)^2 := by
    exact one_le_mul_of_one_le_of_one_le hn' (one_le_pow₀ (by simp))
  have hd : 0 < 100*(n:ℝ)*((j:ℝ)+1)^2-1 := by nlinarith
  rw [coeff, abs_div, abs_div, he, abs_of_neg (show 1 - 100*(n:ℝ)*((j:ℝ)+1)^2 < 0 by linarith), neg_sub]
  apply (div_le_div_of_nonneg_right hw hd.le).trans
  unfold tail
  push_cast
  have hn0 : 0 < (n:ℝ) := by positivity
  rw [show 1/(48*(n:ℝ)*(j+1)) - 1/(48*(n:ℝ)*(j+1+1)) =
      1/(48*(n:ℝ)*(j+1)*(j+1+1)) by field_simp; ring]
  apply one_div_le_one_div_of_le (by positivity)
  have hh : 0 ≤ (n:ℝ) * (j:ℝ) := by positivity
  have hh' : 0 ≤ (n:ℝ) * (j:ℝ)^2 := by positivity
  linarith

theorem small_off_strong {n : ℕ} (hn : 1 ≤ n) (D : ℕ) :
    ∑ i ∈ (range (2*D+1)).erase D, |coeff (100*n) D i| ≤ 1/(24*(n:ℝ)) := by
  have htel : (∑ j ∈ range D, (tail n j - tail n (j+1))) ≤ 1 / (48*(n:ℝ)) := by
    rw [← neg_neg (∑ j ∈ range D, _), ← sum_neg_distrib, sum_congr rfl
      (g := fun i => tail n (i+1) - tail n i) (by intros; rw [neg_sub]), sum_range_sub]
    have hD : 0 ≤ tail n D := by unfold tail; positivity
    have hz : tail n 0 = 1/(48*(n:ℝ)) := by simp [tail]
    linarith
  let f := fun i : ℕ => |coeff (100*n) D i|
  have h₁ : (∑ i ∈ range D, f i) ≤ 1/(48*(n:ℝ)) := by
    rw [← sum_range_reflect f]
    exact (sum_le_sum fun j hj => off_bound hn D _ j (by have := mem_range.mp hj; omega)).trans htel
  have h₂ : (∑ i ∈ range D, f (D + (i+1))) ≤ 1/(48*(n:ℝ)) :=
    (sum_le_sum fun j _ => off_bound hn D _ j (by omega)).trans htel
  change ∑ i ∈ (range (2*D+1)).erase D, f i ≤ _
  rw [sum_erase_eq_sub (mem_range.mpr (by omega)), show 2*D+1 = D+(D+1) by omega,
    sum_range_add, sum_range_succ' (fun i => f (D+i)), add_zero]
  have he : 1/(24*(n:ℝ)) = 2*(1/(48*(n:ℝ))) := by field_simp; ring
  linarith

theorem small_off {n : ℕ} (hn : 1 ≤ n) (D : ℕ) :
    ∑ i ∈ (range (2*D+1)).erase D, |coeff (100*n) D i| ≤ 1/(12*(n:ℝ)) :=
  (small_off_strong hn D).trans (one_div_le_one_div_of_le (by positivity) (by
    linarith [show 0 ≤ (n:ℝ) by positivity]))

def total (C D : ℕ) : ℝ := ∑ i ∈ range (2*D+1), coeff C D i

theorem total_near {n : ℕ} (hn : 1 ≤ n) (D : ℕ) :
    |total (100*n) D - 1| ≤ 1/(12*(n:ℝ)) := by
  have h := (abs_sum_le_sum_abs _ _).trans (small_off hn D)
  rwa [sum_erase_eq_sub (mem_range.mpr (by omega)), coeff_center] at h

end Nodes
end

end Cslib.Communication.Hierarchy.AM
