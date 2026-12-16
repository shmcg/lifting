/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Base

/-!
# Costs of the dyadic descent

At each stage the number of labels in a proposal halves and the noise
rate decreases by a factor of 512. The exponent 9 in the potential makes
the leading terms cancel since 512 = 2^9. The cost of the initial noise
rate contributes the tenth power in the final bound.
-/

@[expose] public section

noncomputable section
namespace UAM.Bounded

def eps (h : ℕ) : ℝ := (1 - 1 / (2:ℝ)^h) / 1000

def budget (c h : ℕ) (τ : ℝ) : ℝ :=
  10^20 * (((2:ℝ)^h)^9 - ((2:ℝ)^h)^3) * ((c:ℝ)+1)^3 / τ

lemma eps_zero : eps 0 = 0 := by simp [eps]

lemma eps_bounds (h : ℕ) : 0 ≤ eps h ∧ eps h ≤ 1/1000 := by
  have hp : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  have hq : 1 / (2:ℝ)^h ≤ 1 := (div_le_one (by positivity)).mpr hp
  unfold eps
  constructor
  · exact div_nonneg (sub_nonneg.mpr hq) (by norm_num)
  · exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by norm_num)

lemma budget_zero (c : ℕ) (τ : ℝ) : budget c 0 τ = 0 := by simp [budget]

private lemma error_step {x b : ℝ} (hx : 0 < x) (hxb : x ≤ b) :
    (1 - 1 / x) / 1000 + 32000 * b * (2 / (10^9 * b^2)) ≤
      (1 - 1 / (x*2)) / 1000 := by
  have hb := hx.trans_le hxb
  field_simp
  linarith only [hx, hxb]

private lemma cost_step {b τ : ℝ} (hb : 1 ≤ b) (ht : 0 < τ) (hu : τ ≤ 1/100) :
    4 + 4*b ≤ 10^14*b^2/τ := by
  apply (le_div_iff₀ ht).mpr
  have h1 : (4+4*b)*τ ≤ (4+4*b)*(1/100) :=
    mul_le_mul_of_nonneg_left hu (by linarith)
  linarith only [h1, hb, mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ b by linarith)]

private lemma budget_step {x y τ : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < τ) :
    10^20 * (x^9 - x^3) * y^3 / (τ/512) + 32000 * (x*y) * (10^14 * (x*y)^2 / τ) ≤
      10^20 * ((x*2)^9 - (x*2)^3) * y^3 / τ := by
  field_simp
  linarith only [show 0 ≤ x^3 * y^3 by positivity]

theorem step_bounds (c h : ℕ) {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 1/100) :
    let b : ℕ := 2^h * (c+1)
    eps h + ((32000*b : ℕ):ℝ) * (2/(10^9*(b:ℝ)^2)) ≤ eps (h+1) ∧
    budget c h (τ/512) + ((32000*b : ℕ):ℝ)*(10^14*(b:ℝ)^2/τ) ≤ budget c (h+1) τ ∧
    budget c h (τ/512) + ((32000*b : ℕ):ℝ)*(4+4*(b:ℝ)) ≤ budget c (h+1) τ := by
  dsimp only [eps, budget]
  push_cast
  rw [pow_succ]
  have hx : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  have hxb : (2:ℝ)^h ≤ 2^h * ((c:ℝ)+1) :=
    le_mul_of_one_le_right (by positivity) (by simp)
  have hb := budget_step (show (0:ℝ) < 2^h by positivity)
    (show 0 < (c:ℝ)+1 by positivity) ht
  refine ⟨error_step (by positivity) hxb, hb, le_trans ?_ hb⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (cost_step (hx.trans hxb) ht hu) (by positivity))

theorem dyadic {k : ℕ} (hk : 1 ≤ k) : ∃ h : ℕ, k < 2^h ∧ 2^h ≤ 2*k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h0 : k = 0
    · subst k; exact ⟨1, by decide, by decide⟩
    obtain ⟨h, h1, h2⟩ := ih (by omega)
    by_cases h3 : k+1 < 2^h
    · exact ⟨h, h3, by omega⟩
    · refine ⟨h+1, ?_⟩
      rw [pow_succ]
      omega

private lemma finish_real {x y k : ℝ} (hx : 0 < x) (hy : 1 ≤ y)
    (hk : 1 ≤ k) (hle : x ≤ 2*k) :
    let B := 10^20 * (x^9 - x^3) * y^3 / (1/(10000*(x*y)))
    10^6 * (B+B+1) ≤ 10^35 * y^4 * k^10 := by
  have yp : 0 < y := by linarith
  have kp : 0 < k := by linarith
  have hu : 10^20 * (x^9 - x^3) * y^3 / (1/(10000*(x*y))) ≤
      10^24 * y^4 * (2*k)^10 := by
    calc
      _ ≤ 10^20 * x^9 * y^3 / (1/(10000*(x*y))) := by
        gcongr
        exact sub_le_self _ (by positivity)
      _ = 10^24 * y^4 * x^10 := by field_simp; ring
      _ ≤ _ := by gcongr
  have hl : 1 ≤ y^4 * k^10 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hy) (one_le_pow₀ hk)
  dsimp only
  linarith only [hu, hl]

theorem finish (n c k h : ℕ) (hk : 1 ≤ k) (hle : 2^h ≤ 2*k)
    (ht : let B := budget c h (1/(10000*((↑(2^h:ℕ):ℝ)*((c:ℝ)+1))))
          (n:ℝ) ≤ 10^6 * (B+B+1)) :
    n ≤ 10^35 * (c+1)^4 * k^10 := by
  apply (Nat.cast_le (α := ℝ)).mp
  dsimp only [budget] at ht
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at ht ⊢
  refine ht.trans (finish_real (x := (2:ℝ)^h) (y := (c:ℝ)+1) (k := (k:ℝ)) (by positivity) (by simp) ?_ ?_)
  · exact_mod_cast hk
  · exact_mod_cast hle

end UAM.Bounded
