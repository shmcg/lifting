import Lifting.Strengthening.CliqueLower
import Lifting.Strengthening.CliqueSample

/-! The common-LP tradeoff for every real additive error a ≥ 0, with
absolute constants independent of n and a. -/
noncomputable section
namespace CliqueLP
open scoped Classical

variable {n m : ℕ} {a : ℝ}

/-- Minimum number of inequalities in a common LP with affine certificates.
The value for negative errors is immaterial. -/
def L (n : ℕ) (a : ℝ) : ℕ :=
  if h : 0 ≤ a then Nat.find (show ∃ m, Nonempty (LP n a m) from ⟨_,exactLP n h⟩) else 0

theorem L_attained (n : ℕ) (ha : 0 ≤ a) : Nonempty (LP n a (L n a)) := by
  rw [L,dite_eq_left ha]
  exact Nat.find_spec (show ∃ m, Nonempty (LP n a m) from ⟨_,exactLP n ha⟩)

theorem L_le (ha : 0 ≤ a) (P : Nonempty (LP n a m)) : L n a ≤ m := by
  rw [L,dite_eq_left ha]
  exact Nat.find_min' _ P

lemma size_bound (hn : 3 ≤ n) (ha : 0 ≤ a) :
    ∃ d : ℕ, (d:ℝ) ≤ 3 + 5*u n a ∧ L n a ≤ (2*n)^2 * 4^d := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  by_cases h : 4*(n:ℝ) ≤ a
  · obtain ⟨p,d,hp,hd,P⟩ := largeErrorLP hn h
    have hu : 0 ≤ u n a := by unfold u; positivity
    exact ⟨d,by linarith,(L_le ha P).trans (by gcongr)⟩
  · have hu : (n:ℝ) ≤ 5*u n a := by
      unfold u
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      nlinarith
    refine ⟨n,by linarith,(L_le ha (exactLP n ha)).trans ?_⟩
    exact Nat.le_mul_of_pos_left _ (by positivity)

theorem upper (hn : 3 ≤ n) (ha : 0 ≤ a) :
    Real.log ((L n a:ℝ)+1) ≤ (11 + 5*Real.log 4) * (Real.log n + u n a) := by
  obtain ⟨d,hd,hm⟩ := size_bound hn ha
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hm' : (L n a:ℝ) + 1 ≤ 2 * ((2*n)^2 * 4^d) := by
    have h₁ : 1 ≤ (2*n)^2 * 4^d := Nat.one_le_of_lt (by positivity)
    exact_mod_cast (show L n a + 1 ≤ 2 * ((2*n)^2 * 4^d) by omega)
  have h₂ := Real.log_le_log (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ n by linarith)
  have h₂' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₄ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h₄' : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Nat.cast_ofNat]
  have hu : 0 ≤ u n a := by unfold u; positivity
  refine le_trans (Real.log_le_log (by positivity) hm') ?_
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (by positivity)]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hd h₄.le,
    mul_nonneg h₄.le (show 0 ≤ Real.log n by linarith)]

/-- Theorem 8.6(ii). Both inequalities hold uniformly in both parameters. -/
theorem tradeoff :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ (n : ℕ) (a : ℝ), 3 ≤ n → 0 ≤ a →
      b * (Real.log n + (n:ℝ)^2/(n+a)) ≤ Real.log ((L n a:ℝ)+1) ∧
      Real.log ((L n a:ℝ)+1) ≤ B * (Real.log n + (n:ℝ)^2/(n+a)) := by
  obtain ⟨b,hb,H⟩ := lower
  have h₄ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨b,11 + 5*Real.log 4,hb,by positivity,?_⟩
  intro n a hn ha
  obtain ⟨P⟩ := L_attained n ha
  exact ⟨H hn ha P,upper hn ha⟩

end CliqueLP
