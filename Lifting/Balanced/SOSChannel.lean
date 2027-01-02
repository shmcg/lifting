module

public import Lifting.Balanced.SOSGoal
public import Lifting.Balanced.SOSConverse

@[expose] public section

/-!
# The two-column experiment as a stochastic kernel

Pairs of zero mass cannot contribute to any of the bounds. We use the prior
on such pairs so that even these rows of the reverse kernel sum to one.
-/
noncomputable section
open Finset Matrix
open scoped BigOperators MatrixOrder Real
namespace Balanced
namespace Gadget
variable {X Y : Type} [Fintype X] [Fintype Y]

def unif (α : Type) [Fintype α] : ℝ := (Fintype.card α : ℝ)⁻¹

lemma unif_mean (u : X → ℝ) : (∑ x, unif X * u x) = 𝔼 x, u x := by
  rw [← Finset.mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, unif]

lemma unif_word {n : ℕ} : (∏ _i : Fin n, unif X) = unif (Fin n → X) := by
  simp [unif]

variable (G : Gadget X Y)
def posterior (w : Y × Y) (x : X) : ℝ :=
  if G.mass w = 0 then unif X else unif X * G.kernel x w / G.mass w

def obs (w : Y × Y) := unif (Y × Y) * G.mass w

lemma post_nn (w : Y × Y) (x : X) : 0 ≤ G.posterior w x := by
  have hm := G.mass_nonneg w
  have h := G.kernel_nonneg x w
  unfold posterior unif
  split <;> positivity

lemma post_sum [Nonempty X] (w : Y × Y) : ∑ x, G.posterior w x = 1 := by
  by_cases h : G.mass w = 0
  · simpa only [posterior,h,ite_true,mul_one,Fintype.expect_const] using
      unif_mean (fun _ : X => (1:ℝ))
  · simp only [posterior,h,ite_false,← sum_div,unif_mean]
    exact div_self h

lemma post_mul (w : Y × Y) (x : X) :
    G.mass w * G.posterior w x = unif X * G.kernel x w := by
  unfold posterior
  split
  · rename_i h; rw [G.mass_mul_zero w h, h, zero_mul, mul_zero]
  · rename_i h; exact mul_div_cancel₀ _ h

lemma post_mean (w : Y × Y) (f : X → ℝ) :
    G.mass w * (∑ x, G.posterior w x * f x) = 𝔼 x, G.kernel x w * f x := by
  rw [← unif_mean, mul_sum]
  exact sum_congr rfl fun x _ => by rw [← mul_assoc, G.post_mul, mul_assoc]

lemma post_marginal [Nonempty Y] (f : X → ℝ) :
    (∑ w, G.obs w * ∑ x, G.posterior w x * f x) = ∑ x, unif X * f x := by
  simp only [obs,mul_assoc, G.post_mean, unif_mean]
  rw [expect_comm]
  simp only [← expect_mul, G.kernel_mean, one_mul]

lemma post_sq (w : Y × Y) (f : X → ℝ) :
    G.mass w * (∑ x, G.posterior w x * f x)^2 = G.mass w * (G.cond f w)^2 := by
  by_cases h : G.mass w = 0
  · simp [h]
  have he := mul_left_cancel₀ h ((G.post_mean w f).trans (G.mass_cond f w).symm)
  rw [he]

def gapRate (l : ℝ) := √(1 - (1-1/l^2)^2/2)

lemma gapRate_bounds {l : ℝ} (hl : 1 < l) : 0 < 1 - (1-1/l^2)^2/2 ∧
    1 - (1-1/l^2)^2/2 < 1 := by
  have h : 1 < l^2 := by nlinarith
  have h0 : 0 < 1-1/l^2 := sub_pos.mpr (div_lt_self (by norm_num) h)
  have h1 : 1-1/l^2 < 1 := sub_lt_self _ (one_div_pos.mpr (by linarith))
  constructor <;> nlinarith

variable [Nonempty X] [Nonempty Y]
@[instance_reducible] def pairedSystem {l : ℝ} (hl : 1 < l) (hs : Spectral G.flip l) : SmoothLift.System where
  X := X
  Y := Y × Y
  fx := inferInstance
  fy := inferInstance
  dx := Classical.typeDecidableEq _
  dy := Classical.typeDecidableEq _
  nx := inferInstance
  ny := inferInstance
  prior := fun _ => unif X
  output := G.obs
  posterior := G.posterior
  pnn _ := by unfold unif; positivity
  onn w := mul_nonneg (by unfold unif; positivity) (G.mass_nonneg w)
  knn := G.post_nn
  ototal := (unif_mean G.mass).trans G.mass_mean
  ktotal := G.post_sum
  marginal := G.post_marginal
  ρ := gapRate l
  pos := Real.sqrt_pos.mpr (gapRate_bounds hl).1
  lt := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using (gapRate_bounds hl).2)
  contraction f := by
    simp only [obs, mul_assoc, G.post_sq, unif_mean, gapRate,
      Real.sq_sqrt (gapRate_bounds hl).1.le]
    exact G.paired_contraction hl hs f

end Gadget
end Balanced
