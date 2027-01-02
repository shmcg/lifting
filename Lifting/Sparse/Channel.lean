import Lifting.Arbitrary.Pairing
import Lifting.Arbitrary.SOSChannel

/-!
# Two contracting channels with a common latent letter

Choose paired columns or paired rows with equal probabilities. In either
orientation the two output letters are conditionally independent. Swapping
the observed pair on the second side changes the prescribed fiber. Each
side has strict contraction on the half where it uses the reverse kernel.
-/
noncomputable section
namespace Arbitrary.Sparse
open Finset
open Gadget (unif unif_mean)
open scoped BigOperators Real

abbrev Latent (X Y : Type) := Gadget.Index X Y

variable {X Y : Type}

/-- Swap the ordered pair, leaving the choice of orientation unchanged. -/
def σ : Latent X Y → Latent X Y
  | .inl w => .inl w.swap
  | .inr w => .inr w.swap

theorem σ_involutive : Function.Involutive (σ (X := X) (Y := Y)) := by
  intro w
  cases w <;> rfl

private def point (x z : X) : ℝ := by
  classical
  exact if x = z then 1 else 0

private lemma point_nn (x z : X) : 0 ≤ point x z := by
  unfold point
  split <;> norm_num

private lemma point_sum [Fintype X] (x : X) : ∑ z, point x z = 1 := by
  classical
  simp [point]

private lemma point_eval [Fintype X] (u : X → ℝ) (x : X) :
    (∑ z, point x z * u z) = u x := by
  classical
  simp [point]

variable [Fintype X] [Fintype Y] (G : Gadget X Y)

def μ : Latent X Y → ℝ := G.weight

def postX : Latent X Y → X → ℝ
  | .inl w => G.posterior w
  | .inr w => point w.1

def postY (w : Latent X Y) : Y → ℝ := postX G.flip w.swap

lemma μ_nn (w : Latent X Y) : 0 ≤ μ G w := G.weight_nonneg w

lemma postX_nn (w : Latent X Y) (x : X) : 0 ≤ postX G w x := by
  rcases w with w|w
  · exact G.post_nn w x
  · exact point_nn w.1 x

lemma postY_nn (w : Latent X Y) (y : Y) : 0 ≤ postY G w y :=
  postX_nn G.flip w.swap y

lemma postX_sum [Nonempty X] (w : Latent X Y) : ∑ x, postX G w x = 1 := by
  rcases w with w|w
  · exact G.post_sum w
  · exact point_sum w.1

lemma postY_sum [Nonempty Y] (w : Latent X Y) : ∑ y, postY G w y = 1 :=
  postX_sum G.flip w.swap

private lemma transpose_sum (f : (Y → ℝ) → ℝ) :
    (∑ w, μ G w * f (postY G w)) =
      ∑ w, μ G.flip w * f (postX G.flip w) := by
  apply Fintype.sum_equiv (Equiv.sumComm _ _)
  intro w
  cases w <;> rfl

variable [Regular G]

lemma μ_swap (w : Latent X Y) : μ G (σ w) = μ G w := by
  cases w <;> simp only [σ, μ, Gadget.weight, Sum.elim_inl, Sum.elim_inr,
    G.mass_swap, G.flip.mass_swap]

/-- The paired-columns orientation, keeping the swapped letter on the right. -/
private lemma pair_fiber (s : Bool) (x : X) (y : Y) :
    (𝔼 w, G.mass w * (G.posterior w x * point (if s then w.2 else w.1) y)) =
      unif X * unif Y * G.dens s x y := by
  have e : (𝔼 w, G.kernel x w * point (if s then w.2 else w.1) y) =
      unif Y * G.dens s x y := by
    have h := G.kernel_selected x (fun t => point t y) s
    rw [← unif_mean (fun t => point t y * G.dens s x t)] at h
    classical
    cases s <;> simpa [Gadget.selected, point] using h
  simp only [← mul_assoc, G.post_mul]
  simp only [mul_assoc, ← mul_expect, e]

/-- The swap can equally be applied to the posterior, by invariance of mass. -/
private lemma swapped_fiber (s : Bool) (x : X) (y : Y) :
    (𝔼 w, G.mass w * (point w.1 y * G.posterior (if s then w.swap else w) x)) =
      unif X * unif Y * G.dens s x y := by
  rw [← pair_fiber G s x y]
  cases s
  · simp [mul_comm (point _ _)]
  · apply Fintype.expect_equiv (Equiv.prodComm _ _)
    intro w
    simp [G.mass_swap, mul_comm (point _ _)]

theorem fiber_one (s : Bool) (x : X) (y : Y) :
    (∑ w, μ G w * postX G w x * postY G (if s then σ w else w) y) =
      unif X * unif Y * G.dens s x y := by
  simp only [μ, mul_assoc]
  rw [G.mix]
  have hl (w : Y × Y) :
      postY G (if s then σ (.inl w) else .inl w) y =
        point (if s then w.2 else w.1) y := by cases s <;> rfl
  have hr (w : X × X) :
      postY G (if s then σ (.inr w) else .inr w) y =
        G.flip.posterior (if s then w.swap else w) y := by cases s <;> rfl
  simp only [hl, hr, postX, pair_fiber G s x y, swapped_fiber G.flip s y x, G.flip_dens]
  ring

variable [Nonempty X] [Nonempty Y]

lemma μ_total : ∑ w, μ G w = 1 := by
  have h := G.mix (fun _ => 1)
  simpa [μ, G.mass_mean, G.flip.mass_mean, show (1:ℝ) + 1 = 2 by norm_num] using h

omit [Nonempty X] [Nonempty Y] in
lemma postX_marginal (u : X → ℝ) :
    (∑ w, μ G w * (∑ x, postX G w x * u x)) = ∑ x, unif X * u x := by
  unfold μ
  rw [G.mix]
  simp only [postX, G.post_mean, point_eval, G.flip.mass_integral, unif_mean]
  rw [expect_comm]
  simp only [← expect_mul, G.kernel_mean, one_mul]
  ring

omit [Nonempty X] [Nonempty Y] in
lemma postY_marginal (u : Y → ℝ) :
    (∑ w, μ G w * (∑ y, postY G w y * u y)) = ∑ y, unif Y * u y :=
  (transpose_sum G (fun p => ∑ y, p y * u y)).trans (postX_marginal G.flip u)

private def rate (hc : ∀ b, Connected G b) : ℝ :=
  √((1 + (G.paired_contraction hc).choose) / 2)

private lemma rate_pos (hc : ∀ b, Connected G b) : 0 < rate G hc := by
  have h := (G.paired_contraction hc).choose_spec.1
  unfold rate
  positivity

private lemma rate_lt (hc : ∀ b, Connected G b) : rate G hc < 1 := by
  apply (Real.sqrt_lt' zero_lt_one).mpr
  linarith only [(G.paired_contraction hc).choose_spec.2.1]

private lemma postX_contraction (hc : ∀ b, Connected G b) (u : X → ℝ) :
    (∑ w, μ G w * (∑ x, postX G w x * u x)^2) ≤
      (∑ x, unif X * u x)^2 + (rate G hc)^2 *
       ((∑ x, unif X * u x^2) - (∑ x, unif X * u x)^2) := by
  have h := (G.paired_contraction hc).choose_spec
  unfold μ rate
  rw [G.mix, Real.sq_sqrt (by linarith only [h.1])]
  simp only [postX, G.post_sq, point_eval, G.flip.mass_integral (fun x => u x ^ 2),
    unif_mean]
  have e := h.2.2 u
  unfold Balanced.variance at e
  refine le_trans (div_le_div_of_nonneg_right (add_le_add_left e _) (by norm_num)) ?_
  exact le_of_eq (by ring!)

@[instance_reducible] def systemX (hc : ∀ b, Connected G b) : SmoothLift.System where
  X := X
  Y := Latent X Y
  fx := inferInstance
  fy := inferInstance
  dx := Classical.typeDecidableEq _
  dy := Classical.typeDecidableEq _
  nx := inferInstance
  ny := inferInstance
  prior := fun _ => unif X
  output := μ G
  posterior := postX G
  pnn _ := by unfold unif; positivity
  onn := μ_nn G
  knn := postX_nn G
  ototal := μ_total G
  ktotal := postX_sum G
  marginal := postX_marginal G
  ρ := rate G hc
  pos := rate_pos G hc
  lt := rate_lt G hc
  contraction := postX_contraction G hc

@[instance_reducible] def systemY (hc : ∀ b, Connected G b) : SmoothLift.System where
  X := Y
  Y := Latent X Y
  fx := inferInstance
  fy := inferInstance
  dx := Classical.typeDecidableEq _
  dy := Classical.typeDecidableEq _
  nx := inferInstance
  ny := inferInstance
  prior := fun _ => unif Y
  output := μ G
  posterior := postY G
  pnn _ := by unfold unif; positivity
  onn := μ_nn G
  knn := postY_nn G
  ototal := μ_total G
  ktotal := postY_sum G
  marginal := postY_marginal G
  ρ := rate G.flip (fun b => G.flip_connected b (hc b))
  pos := rate_pos _ _
  lt := rate_lt _ _
  contraction u := (transpose_sum G (fun p => (∑ y, p y * u y)^2)).trans_le
    (postX_contraction G.flip (fun b => G.flip_connected b (hc b)) u)

end Arbitrary.Sparse
