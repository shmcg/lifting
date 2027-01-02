module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
Polylogarithmic bounds for the nonuniform circuit families in Section 4.
The additive two keeps the logarithmic base uniformly above one.
-/

namespace PHCC

open Filter

/-- An eventually polylogarithmic function of the input length. -/
def PL (a : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, a n ≤ (Nat.log 2 n + 2)^k

namespace PL

variable {a b : ℕ → ℕ}

theorem const (c : ℕ) : PL (fun _ => c) := by
  refine ⟨c, Eventually.of_forall fun n => ?_⟩
  exact (Nat.lt_pow_self (by omega : 1 < Nat.log 2 n + 2)).le

theorem base : PL (fun n => Nat.log 2 n + 2) := by
  refine ⟨1, Eventually.of_forall fun n => ?_⟩
  exact (Nat.pow_one _).symm.le

theorem mono (ha : PL a) (h : ∀ᶠ n in atTop, b n ≤ a n) : PL b := by
  obtain ⟨k, hk⟩ := ha
  refine ⟨k, ?_⟩
  filter_upwards [h, hk] with n hn hn'
  exact hn.trans hn'

theorem add (ha : PL a) (hb : PL b) : PL (fun n => a n + b n) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  refine ⟨max i j + 1, ?_⟩
  filter_upwards [hi, hj] with n hn hn'
  have hp : 0 < Nat.log 2 n + 2 := by omega
  have h₁ := hn.trans (Nat.pow_le_pow_right hp (le_max_left i j))
  have h₂ := hn'.trans (Nat.pow_le_pow_right hp (le_max_right i j))
  rw [Nat.pow_succ]
  refine (Nat.add_le_add h₁ h₂).trans ?_
  rw [← Nat.mul_two]
  exact Nat.mul_le_mul_left _ (by omega)

theorem mul (ha : PL a) (hb : PL b) : PL (fun n => a n * b n) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  refine ⟨i + j, ?_⟩
  filter_upwards [hi, hj] with n hn hn'
  rw [Nat.pow_add]
  exact Nat.mul_le_mul hn hn'

theorem pow (ha : PL a) (k : ℕ) : PL (fun n => (a n)^k) := by
  obtain ⟨i, hi⟩ := ha
  refine ⟨i * k, ?_⟩
  filter_upwards [hi] with n hn
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left hn k

/-- Each fixed power of the shifted logarithm is eventually at most n.
Evaluate polynomial versus exponential growth at log₂(n) + 2. -/
theorem small (ha : PL a) : ∀ᶠ n in atTop, a n ≤ n := by
  obtain ⟨k, hk⟩ := ha
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  filter_upwards [hk, eventually_ge_atTop (2^N : ℕ)] with n hn hn'
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hn'
  have hp : n ≠ 0 := by
    have : 0 < (2 : ℕ)^N := by positivity
    omega
  refine hn.trans (le_trans ?_ (Nat.pow_log_le_self 2 hp))
  have h := hN (Nat.log 2 n + 2) (by omega)
  have he : ((↑(Nat.log 2 n + 2) : ℝ))^k < (2 : ℝ)^(Nat.log 2 n) := by
    have ht := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2^(Nat.log 2 n + 2))).mp h
    rw [pow_add] at ht
    linarith
  exact_mod_cast he.le

theorem log (a : ℕ → ℕ) (ha : ∀ᶠ n in atTop, a n ≤ n) :
    PL (fun n => Nat.log 2 (a n) + 2) := by
  apply base.mono
  filter_upwards [ha] with n hn
  exact Nat.add_le_add_right (Nat.log_mono_right hn) 2

/-- Powers of a linearly shifted input length with polylogarithmic exponent
are bounded by two to a polylogarithmic power. -/
theorem exponential (ha : PL a) (c : ℕ) :
    ∃ b : ℕ → ℕ, PL b ∧ ∀ᶠ n in atTop, (n + c + 2)^(a n) ≤ 2^(b n) := by
  refine ⟨_, base.mul ha, ?_⟩
  filter_upwards [eventually_ge_atTop (c + 2)] with n hn
  rw [Nat.pow_mul]
  apply Nat.pow_le_pow_left
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [Nat.pow_succ]
  omega

end PL

/-- A prime power covers any positive target within a factor of the prime. -/
theorem prime_cover (p m : ℕ) (hp : p.Prime) :
    ∃ a : ℕ, m + 1 ≤ p^a ∧ p^a ≤ p * (m + 1) := by
  refine ⟨(Nat.log p (m + 1)).succ, (Nat.lt_pow_succ_log_self hp.one_lt _).le, ?_⟩
  rw [Nat.pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.succ_ne_zero _))

end PHCC
