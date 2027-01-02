import Lifting.Arbitrary.BalancedCase
import Lifting.Arbitrary.Recovery

/-! The six-coordinate masked inner product and its exact operator norm.
All norms are for uniform probability spaces. -/
noncomputable section
namespace MaskedIP
open Balanced (sgn)
open Finset Real Arbitrary
open scoped BigOperators

abbrev V := Fin 6 → Bool
abbrev Letter := V × Bool

/-- The sign matrix of inner product over six bits. -/
def walsh (x y : V) : ℝ := ∏ i, sgn (x i && y i)

lemma walsh_sq (x y : V) : walsh x y ^ 2 = 1 := by
  rw [walsh, ← prod_pow]
  exact prod_eq_one fun i _ => by cases (x i && y i) <;> norm_num [sgn]

lemma orthogonal (y t : V) :
    (𝔼 x, walsh x y * walsh x t) = if y = t then 1 else 0 := by
  split
  · rename_i h
    simp only [h, ← sq, walsh_sq, Fintype.expect_const]
  · rename_i h
    simp only [walsh, ← prod_mul_distrib]
    rw [Balanced.Signed.tensorMean (fun i x => sgn (x && y i) * sgn (x && t i))]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
    cases hy : y i <;> cases ht : t i <;> simp_all [sgn]

lemma card_v : Fintype.card V = 64 := by norm_num [V,Fintype.card_fun]

lemma walsh_energy (u : V → ℝ) :
    (𝔼 x, (𝔼 y, walsh x y * u y)^2) = (1/64:ℝ) * 𝔼 y, u y ^ 2 := by
  have hd (x : V) : (𝔼 y, walsh x y * u y)^2 =
      𝔼 y, 𝔼 t, (walsh x y * walsh x t) * (u y * u t) := by
    rw [sq,expect_mul]
    refine expect_congr rfl fun y _ => ?_
    rw [mul_expect]
    exact expect_congr rfl fun t _ => by ring
  simp_rw [hd]
  rw [expect_comm, mul_expect]
  refine expect_congr rfl fun y _ => ?_
  rw [expect_comm]
  simp only [← expect_mul, orthogonal]
  rw [Fintype.expect_eq_sum_div_card, card_v]
  simp [ite_mul]
  ring

def masked : Balanced.Gadget Letter Letter where
  g x y := sgn x.2 * sgn y.2 * walsh x.1 y.1
  sign x y := by
    have h : (sgn x.2 * sgn y.2 * walsh x.1 y.1)^2 = 1 := by
      rw [mul_pow,walsh_sq]
      cases x.2 <;> cases y.2 <;> norm_num [sgn]
    exact sq_eq_one_iff.mp h
  row x := by
    rw [Balanced.eprod]
    have h (y : V) : (𝔼 b, sgn x.2 * sgn b * walsh x.1 y) = 0 := by
      rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
      norm_num [sgn]
    simp only [h,Fintype.expect_const]
  col y := by
    rw [Balanced.eprod]
    have h (x : V) : (𝔼 a, sgn a * sgn y.2 * walsh x y.1) = 0 := by
      rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
      cases y.2 <;> norm_num [sgn]
    simp only [h,Fintype.expect_const]

def diff (v : Letter → ℝ) (y : V) := (v (y,false) - v (y,true)) / 2

lemma energy (v : Letter → ℝ) :
    (𝔼 x, (𝔼 y, masked.g x y * v y)^2) = (1/64:ℝ) * 𝔼 y, diff v y ^ 2 := by
  have h (x : Letter) : (𝔼 y, masked.g x y * v y) =
      sgn x.2 * (𝔼 y, walsh x.1 y * diff v y) := by
    rw [Balanced.eprod,mul_expect]
    refine expect_congr rfl fun y _ => ?_
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
    cases h : x.2 <;> norm_num [masked,h,sgn,diff] <;> ring
  simp_rw [h, mul_pow,show ∀ b, (sgn b)^2 = 1 by intro b; cases b <;> norm_num [sgn],one_mul]
  rw [Balanced.eprod]
  simp only [Fintype.expect_const,walsh_energy]

lemma norm_bound : Balanced.NormBound masked (1/8) := by
  intro v
  rw [energy, show (1/8:ℝ)^2 = 1/64 by norm_num, Balanced.eprod (fun y => v y ^ 2)]
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun y _ => ?_) (by norm_num)
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  norm_num [diff]
  nlinarith [sq_nonneg (v (y,false) + v (y,true))]

theorem norm_exact {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Balanced.NormBound masked ρ ↔ 1/8 ≤ ρ := by
  constructor
  · intro h
    have hn := h (fun y => sgn y.2)
    rw [energy] at hn
    have hD (y : V) : diff (fun z => sgn z.2) y = 1 := by norm_num [diff,sgn]
    have hS (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]
    simp only [hD,hS,one_pow,Fintype.expect_const,mul_one] at hn
    nlinarith
  · intro h v
    exact (norm_bound v).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) h _) (expect_nonneg fun _ _ => sq_nonneg _))

abbrev gadget := ofBalanced masked

theorem combinatorial : Combinatorial gadget := by
  have h := (Balanced.spectral_iff_norm masked (show (0:ℝ)<1/8 by norm_num)).mpr norm_bound
  refine (signed_iff gadget).mp ⟨(1/8:ℝ)⁻¹,by norm_num,?_⟩
  exact (ofBalanced_signed_iff masked _).mpr
    ((Balanced.signed_iff_spectral masked (by norm_num)).mpr h)

end MaskedIP
