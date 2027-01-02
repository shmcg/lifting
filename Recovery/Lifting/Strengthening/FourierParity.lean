import Lifting.Strengthening.FourierMass

noncomputable section
namespace Arbitrary.Fourier
open Finset Filter
open Balanced (Word fourier sgn chi weightedMass)
open Balanced.Swap (DegreeLT)
open Balanced.Signed (tensorMean)
open scoped BigOperators
variable {n : ℕ}

def parityTerm (n : ℕ) (b : Bool) (p : ℝ) (z : Word n) : ℝ :=
  (∏ i, (1 - p + p * sgn b * sgn (z i))) / 4

lemma parity_mass (b : Bool) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (t : ℝ) :
    weightedMass t (parityTerm n b p) = (t*p + (1-p))^n / 4 := by
  have hz (S : Finset (Fin n)) : |fourier (parityTerm n b p) S| =
      (∏ _ ∈ S, p) * (∏ _ ∈ Sᶜ, (1-p)) / 4 := by
    have eq : fourier (parityTerm n b p) S =
        fourier (fun z => ∏ i, (1-p + p * sgn b * sgn (z i))) S / 4 := by
      simp only [fourier, parityTerm, div_eq_mul_inv, expect_mul]
      refine expect_congr rfl fun i _ => ?_
      ring
    have hsgn : |sgn b| = 1 := by cases b <;> norm_num [sgn]
    rw [eq,affine_prod (fun _ => 1-p) (fun _ => p * sgn b)]
    simp [abs_div,abs_mul,hsgn,abs_of_pos hp, abs_of_nonneg (sub_nonneg.mpr hp1)]
  have he := Fintype.prod_add (fun _ : Fin n => t*p) (fun _ => 1-p)
  simp only [prod_const,card_univ,Fintype.card_fin] at he
  rw [weightedMass, he, sum_div]
  refine sum_congr rfl fun S _ => ?_
  rw [hz, prod_const, prod_const, mul_pow]
  ring

theorem parity (b : Bool) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (f : Word n → ℝ) (a : ℝ),
      (∀ z, f z = a + (∏ i, (1-p+p*sgn b*sgn (z i)))/4) → Hard C f := by
  have hp2 : 0 < 1-p/2 := by linarith
  obtain ⟨C,hC,hN⟩ := rate (r := (1-p/2)⁻¹) (B := 2) (K := 2)
    ((one_lt_inv₀ hp2).mpr (by linarith)) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [hN] with n hn
  intro f a hf d q hq he
  have hq' : DegreeLT (d+1) (fun z => q z + -a) :=
    hq.add (.depends ∅ (by simp) (fun _ => -a) (by intros; rfl))
  have eq : (fun z => f z - q z) = fun z => parityTerm n b p z - (q z + -a) := by
    funext z
    rw [hf, parityTerm]
    ring
  rw [eq] at he
  have H := compare_mass (t := 1/2) (by norm_num) (by norm_num) hq' he
  have h1 := parity_mass (n := n) b hp hp1 1
  rw [show 1*p+(1-p)=1 by ring,one_pow] at h1
  simp only [weightedMass,one_pow,one_mul] at h1
  rw [h1, parity_mass b hp hp1, show 1/2*p+(1-p) = 1-p/2 by ring,
    show (1/2:ℝ)⁻¹=2 by norm_num] at H
  apply hn
  rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
  linarith

end Arbitrary.Fourier
