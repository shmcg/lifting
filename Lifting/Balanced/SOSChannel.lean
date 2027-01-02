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

end Gadget

namespace Swap
open Gadget (unif unif_mean)
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {T : Type} [PairChannel T X Y] (G : T)

def posterior (w : Y × Y) (x : X) : ℝ :=
  if pairMass G w = 0 then unif X else unif X * PairChannel.pair G x w / pairMass G w

def obs (w : Y × Y) := unif (Y × Y) * pairMass G w

omit [Fintype Y] in
lemma post_nn (w : Y × Y) (x : X) : 0 ≤ posterior G w x := by
  have hm := pairMass_nonneg G w
  have h := PairChannel.nn G x w
  unfold posterior unif
  split <;> positivity

omit [Fintype Y] in
lemma post_sum [Nonempty X] (w : Y × Y) : ∑ x, posterior G w x = 1 := by
  by_cases h : pairMass G w = 0
  · simpa only [posterior,h,ite_true,mul_one,Fintype.expect_const] using
      unif_mean (fun _ : X => (1:ℝ))
  · simp only [posterior,h,ite_false,← sum_div,unif_mean]
    exact div_self h

omit [Fintype Y] in
lemma post_mul (w : Y × Y) (x : X) :
    pairMass G w * posterior G w x = unif X * PairChannel.pair G x w := by
  unfold posterior
  split
  · rename_i h; rw [pair_zero G w h, h, zero_mul, mul_zero]
  · rename_i h; exact mul_div_cancel₀ _ h

omit [Fintype Y] in
lemma post_mean (w : Y × Y) (f : X → ℝ) :
    pairMass G w * (∑ x, posterior G w x * f x) = 𝔼 x, PairChannel.pair G x w * f x := by
  rw [← unif_mean, mul_sum]
  exact sum_congr rfl fun x _ => by rw [← mul_assoc, post_mul G, mul_assoc]

lemma post_marginal [UniformPair G] [Nonempty Y] (f : X → ℝ) :
    (∑ w, obs G w * ∑ x, posterior G w x * f x) = ∑ x, unif X * f x := by
  simp only [obs,mul_assoc, post_mean G, unif_mean]
  rw [expect_comm]
  simp only [← expect_mul, pair_mean_one G, one_mul]

omit [Fintype Y] in
lemma post_sq (w : Y × Y) (f : X → ℝ) :
    pairMass G w * (∑ x, posterior G w x * f x)^2 = pairMass G w * (pairCond G f w)^2 := by
  by_cases h : pairMass G w = 0
  · simp [h]
  have he := mul_left_cancel₀ h ((post_mean G w f).trans (pairMass_cond G f w).symm)
  rw [he]

variable [Nonempty X] [Nonempty Y] [UniformPair G]

/-- The same posterior system works with either source of contraction. -/
@[instance_reducible] def systemOfContraction {k : ℝ} (hk : 0 < k) (hk' : k < 1)
    (hs : ∀ u, (𝔼 w, pairMass G w * (pairCond G u w)^2) ≤ (𝔼 x, u x)^2 + k * Balanced.variance u) : SmoothLift.System where
  X := X
  Y := Y × Y
  fx := inferInstance
  fy := inferInstance
  dx := Classical.typeDecidableEq _
  dy := Classical.typeDecidableEq _
  nx := inferInstance
  ny := inferInstance
  prior := fun _ => unif X
  output := obs G
  posterior := posterior G
  pnn _ := by unfold unif; positivity
  onn w := mul_nonneg (by unfold unif; positivity) (pairMass_nonneg G w)
  knn := post_nn G
  ototal := (unif_mean (pairMass G)).trans (pairMass_mean G)
  ktotal := post_sum G
  marginal := post_marginal G
  ρ := √k
  pos := Real.sqrt_pos.mpr hk
  lt := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hk')
  contraction f := by
    simp only [obs, mul_assoc, post_sq G, unif_mean, Real.sq_sqrt hk.le]
    exact hs f

end Swap

namespace Gadget
variable {X Y : Type} [Fintype X] [Fintype Y]
variable (G : Gadget X Y)

def posterior (w : Y × Y) (x : X) : ℝ := Balanced.Swap.posterior G w x
def obs (w : Y × Y) : ℝ := Balanced.Swap.obs G w

lemma post_nn (w : Y × Y) (x : X) : 0 ≤ G.posterior w x :=
  Balanced.Swap.post_nn G w x

lemma post_sum [Nonempty X] (w : Y × Y) : ∑ x, G.posterior w x = 1 :=
  Balanced.Swap.post_sum G w

lemma post_mul (w : Y × Y) (x : X) :
    G.mass w * G.posterior w x = unif X * G.kernel x w :=
  Balanced.Swap.post_mul G w x

lemma post_mean (w : Y × Y) (f : X → ℝ) :
    G.mass w * (∑ x, G.posterior w x * f x) = 𝔼 x, G.kernel x w * f x :=
  Balanced.Swap.post_mean G w f

lemma post_marginal [Nonempty Y] (f : X → ℝ) :
    (∑ w, G.obs w * ∑ x, G.posterior w x * f x) = ∑ x, unif X * f x :=
  Balanced.Swap.post_marginal G f

lemma post_sq (w : Y × Y) (f : X → ℝ) :
    G.mass w * (∑ x, G.posterior w x * f x)^2 = G.mass w * (G.cond f w)^2 :=
  Balanced.Swap.post_sq G w f

def gapRate (l : ℝ) := √(1 - (1-1/l^2)^2/2)

lemma gapRate_bounds {l : ℝ} (hl : 1 < l) : 0 < 1 - (1-1/l^2)^2/2 ∧
    1 - (1-1/l^2)^2/2 < 1 := by
  have h : 1 < l^2 := by nlinarith
  have h0 : 0 < 1-1/l^2 := sub_pos.mpr (div_lt_self (by norm_num) h)
  have h1 : 1-1/l^2 < 1 := sub_lt_self _ (one_div_pos.mpr (by linarith))
  constructor <;> nlinarith

variable [Nonempty X] [Nonempty Y]
@[instance_reducible] def pairedSystem {l : ℝ} (hl : 1 < l) (hs : Spectral G.flip l) : SmoothLift.System :=
  Swap.systemOfContraction G (gapRate_bounds hl).1 (gapRate_bounds hl).2 (G.paired_contraction hl hs)

end Gadget
end Balanced
