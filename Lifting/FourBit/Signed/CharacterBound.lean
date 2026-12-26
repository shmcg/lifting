module

public import Lifting.FourBit.Signed.Layers

/-! # Controlling divided differences by Fourier mass

The gain three of the nine-address selector leaves a factor two per order
of differentiation. The first order saves an additional factor of 3/2.
-/

@[expose] public section
noncomputable section
namespace FourBit.Signed
open Finset
open scoped BigOperators

variable {n d : ℕ} {T : Finset ℕ}

/-- The mean product bound for d knots. -/
def price (n d : ℕ) : ℝ := (n.descFactorial d : ℝ) / 2 ^ d

lemma price_nn (n d : ℕ) : 0 ≤ price n d := by unfold price; positivity

lemma price_pos (hd : d ≤ n) : 0 < price n d := by
  unfold price
  have := Nat.descFactorial_pos.mpr hd
  positivity

private lemma binom_bound (j k : ℕ) : 3 * 2^k * j.choose (k+1) ≤ 3^j := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [Nat.choose_succ_succ, mul_add, pow_succ]
    cases k with
    | zero =>
      have h (i : ℕ) : 3 * i ≤ 3^i := by
        induction i with
        | zero => simp
        | succ i ih' =>
          rw [pow_succ]
          cases i with
          | zero => norm_num
          | succ a => omega
      simp only [Nat.choose_zero_right, Nat.choose_one_right, pow_zero, mul_one]
      have hh := (h (j+1)).trans_eq (pow_succ _ _)
      omega
    | succ k =>
      have he : 3 * 2^(k+1) * j.choose (k+1) ≤ 2 * 3^j := by
        rw [show 3 * 2^(k+1) * j.choose (k+1) = 2 * (3 * 2^k * j.choose (k+1)) by ring]
        exact Nat.mul_le_mul_left _ (ih k)
      exact (Nat.add_le_add he (ih (k+1))).trans_eq (by ring)

private lemma dd_char (s : Mask n) (hc : T.card = d+1) (ht : ∀ t ∈ T, t ≤ n) :
    price n d * |dd T (layer (character s))| ≤ ((weight s).choose d : ℝ) := by
  have hd : d ≤ n := by
    have ha : T ⊆ range (n+1) := fun t h => mem_range.mpr (Nat.lt_succ_of_le (ht t h))
    have := card_le_card ha
    rw [card_range, hc] at this
    omega
  have hpos : (0:ℝ) < n.descFactorial d := by exact_mod_cast Nat.descFactorial_pos.mpr hd
  have h := dd_bound hc ht (P := layer (character s))
    (C := 2^d * ((weight s).descFactorial d : ℝ) / n.descFactorial d)
    (fun w hw => (le_div_iff₀ hpos).mpr (layer_difference s d w hw))
  have h' := (le_div_iff₀ hpos).mp h
  rw [Nat.descFactorial_eq_factorial_mul_choose (weight s), Nat.cast_mul] at h'
  unfold price
  have hp : (0:ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  field_simp
  apply le_of_mul_le_mul_left _ hp
  linarith only [h']

private lemma dd_expand (P : Mask n → ℝ) :
    dd T (layer P) = ∑ s, fourier P s * dd T (layer (character s)) := by
  have hl (w : ℕ) : layer P w = ∑ s, fourier P s * layer (character s) w := by
    simp only [layer, layerSum, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm (f := fun s z => fourier P s * _)]
    simp only [mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, inversion]
  unfold dd
  simp_rw [hl, mul_sum]
  rw [sum_comm (f := fun s t => fourier P s * _)]
  simp only [div_eq_mul_inv, sum_mul, mul_assoc]

theorem dd_price (P : Mask n → ℝ) (hp : weightedMass 3 P ≤ 1)
    (hc : T.card = d+1+1) (ht : ∀ t ∈ T, t ≤ n) :
    3 * 2^d * (price n (d+1) * |dd T (layer P)|) ≤ 1 := by
  rw [dd_expand]
  apply le_trans _ hp
  unfold weightedMass
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (price_nn _ _)) (by positivity)).trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [abs_mul, mul_left_comm (price n (d+1)) _, mul_left_comm (3 * 2^d) _,
    mul_comm _ |fourier P s|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left (dd_char s hc ht) (by positivity)).trans ?_
  exact_mod_cast binom_bound (weight s) d

end FourBit.Signed
