import Lifting.Revision.CliqueLower
import Lifting.Analytic.SlackSeparation

/-! Assemble the three regimes of the one-sided error bound. -/
noncomputable section
namespace CliquePSD
open CliqueLP Real
open scoped Classical

variable {n r : ℕ} {η : ℝ}

/-- The order-minimizing definition agrees with the minimum of PSD ranks. -/
theorem rankUp_attained (n : ℕ) (hη : η ≤ 1) :
    IsLeast {r | ∃ T : Choice n → Cut n → ℝ,
      (∀ x y, H x y ≤ T x y ∧ T x y ≤ H x y + (1-η)/4) ∧ psdRank T = r}
      (rankUp n η) := by
  have hm := rankUp_min n hη
  have good (T : Choice n → Cut n → ℝ)
      (ht : ∀ x y, H x y ≤ T x y ∧ T x y ≤ H x y + (1-η)/4) :=
    min_psd T (fun x y => (H_nonneg _ _).trans (ht x y).1)
  constructor
  · obtain ⟨T,ht,hf⟩ := hm.1
    exact ⟨T,ht,le_antisymm ((good T ht).2 hf) (hm.2 ⟨T,ht,(good T ht).1⟩)⟩
  · intro r hr
    obtain ⟨T,ht,rfl⟩ := hr
    exact hm.2 ⟨T,ht,(good T ht).1⟩

/-- Compatibility with the previously verified separation of the two error models. -/
theorem rankUp_at_inverse_square (n : ℕ) :
    rankUp n (1/(n:ℝ)^2) = independentRank n := rfl

lemma upper_small (ho : Odd n) (hn : 3 ≤ n) (h₁ : η ≤ 1) (hη : η ≤ 1/(n:ℝ)^2) :
    log (1+(rankUp n η:ℝ)) ≤ 3 * log n := by
  have hr : (rankUp n η:ℝ) ≤ 3*n+1 := by
    exact_mod_cast ((rankUp_min n h₁).2 (near_small ho (by omega) hη))
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h : 1+(rankUp n η:ℝ) ≤ (n:ℝ)^3 := by
    nlinarith [pow_le_pow_left₀ (by norm_num) hn' 3,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hn' 2) (Nat.cast_nonneg n)]
  have hlog := log_le_log (by positivity) h
  rw [log_pow] at hlog
  norm_num at hlog
  exact hlog

lemma upper_large (hn : 3 ≤ n) (h₁ : η ≤ 1) (hη : 1/4096 ≤ η) :
    log (1+(rankUp n η:ℝ)) ≤ 448 * (n * √η) := by
  have hr : (rankUp n η:ℝ) ≤ (4:ℝ)^n := by
    exact_mod_cast ((rankUp_min n h₁).2 (near_diagonal n h₁))
  have h : 1+(rankUp n η:ℝ) ≤ (8:ℝ)^n := by
    rw [show (8:ℝ) = 2 * 4 by norm_num, mul_pow]
    have h₂ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n by omega)
    rw [pow_one] at h₂
    nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=n)]
  have hlog := log_le_log (by positivity) h
  rw [log_pow] at hlog
  have hs : 1/64 ≤ √η := by nlinarith [sq_sqrt (by linarith : 0 ≤ η),sqrt_nonneg η]
  linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8))
      (Nat.cast_nonneg n)]

/-- Combining the intermediate sparse square bound with the two elementary
fibers of the upper bound and the uniform lower bound. -/
theorem rankUp_curve_of_mid (hmid : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, Odd n → 3 ≤ n →
    ∀ η : ℝ, 1/(n:ℝ)^2 ≤ η → η ≤ 1/4096 → ∃ r : ℕ, NearOrder n η r ∧
      log (1+(r:ℝ)) ≤ K * (log n + n * √η)) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ n : ℕ, Odd n → 3 ≤ n → ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      b * (log n + n * √η) ≤ log (1+(rankUp n η:ℝ)) ∧
      log (1+(rankUp n η:ℝ)) ≤ B * (log n + n * √η) := by
  obtain ⟨b,hb,hl⟩ := rankUp_lower
  obtain ⟨K,hK,hu⟩ := hmid
  refine ⟨b,K+448,hb,by positivity,?_⟩
  intro n ho hn η h₀ h₁
  refine ⟨hl n ho hn η h₀ h₁,?_⟩
  have hn' : 0 ≤ log n := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hp : 0 ≤ (n:ℝ)*√η := by positivity
  have hK' : 0 ≤ K * (log n + n * √η) := by positivity
  rcases le_total η (1/(n:ℝ)^2) with hsmall|hsmall
  · linarith [upper_small ho hn h₁ hsmall]
  rcases le_total (1/4096:ℝ) η with hlarge|hlarge
  · linarith [upper_large hn h₁ hlarge]
  obtain ⟨r,hr,h⟩ := hu n ho hn η hsmall hlarge
  have hm : (rankUp n η:ℝ) ≤ r := by exact_mod_cast ((rankUp_min n h₁).2 hr)
  refine (log_le_log (by positivity) (add_le_add_right hm (1:ℝ))).trans ?_
  linarith

end CliquePSD
