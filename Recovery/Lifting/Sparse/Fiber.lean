import Lifting.Sparse.Channel
import Lifting.Arbitrary.SOSApply

/-!
# Word fibers of the common mixed channel

Tensorize the single-letter coupling and disintegrate the lifted matrix
pairing into a correlation of the two conditional mean matrices.
-/
noncomputable section
namespace Arbitrary.Sparse
open Finset
open Balanced (Word)
open Balanced.Swap (Mat frobSq shift)
open Gadget (unif unif_word unif_mean)
open scoped BigOperators MatrixOrder

variable {X Y W U : Type} {n r : ℕ}

def twist (z : Word n) (w : Fin n → Latent X Y) : Fin n → Latent X Y :=
  fun i => if z i then σ (w i) else w i

@[simp] lemma σ_σ (w : Latent X Y) : σ (σ w) = w := σ_involutive w

lemma twist_twist (z t : Word n) (w : Fin n → Latent X Y) :
    twist z (twist t w) = twist (shift t z) w := by
  funext i
  cases hz : z i <;> cases ht : t i <;> simp [twist, shift, hz, ht]

lemma twist_involutive (z : Word n) :
    Function.Involutive (twist (X := X) (Y := Y) z) := by
  intro w
  funext i
  cases hz : z i <;> simp [twist, hz]

section Kernel
variable [Fintype U]

def smooth (k : W → U → ℝ) (A : (Fin n → U) → Mat (Fin r)) (w : Fin n → W) :
    Mat (Fin r) :=
  ∑ x : Fin n → U, (∏ i, k (w i) (x i)) • A x

lemma smooth_psd (k : W → U → ℝ) (hk : ∀ w x, 0 ≤ k w x)
    (A : (Fin n → U) → Mat (Fin r)) (hA : ∀ x, (A x).PosSemidef) (w : Fin n → W) :
    (smooth k A w).PosSemidef :=
  Matrix.posSemidef_sum univ fun x _ =>
    (hA x).smul (prod_nonneg fun i _ => hk (w i) (x i))

lemma smooth_trace (k : W → U → ℝ) (hk : ∀ w x, 0 ≤ k w x)
    (hsum : ∀ w, ∑ x, k w x = 1) (A : (Fin n → U) → Mat (Fin r))
    (ht : ∀ x, (A x).trace ≤ 1) (w : Fin n → W) : (smooth k A w).trace ≤ 1 := by
  simp only [smooth, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  calc
    _ ≤ ∑ x : Fin n → U, ∏ i, k (w i) (x i) := by
      refine sum_le_sum fun x _ => ?_
      exact mul_le_of_le_one_right (prod_nonneg fun i _ => hk (w i) (x i)) (ht x)
    _ = 1 := by
      rw [← Fintype.prod_sum (fun i => k (w i))]
      simp only [hsum, prod_const_one]

theorem smooth_energy (k : W → U → ℝ) (hk : ∀ w x, 0 ≤ k w x)
    (hsum : ∀ w, ∑ x, k w x = 1) (A : (Fin n → U) → Mat (Fin r))
    (hA : ∀ x, (A x).PosSemidef) (ht : ∀ x, (A x).trace ≤ 1) (w : Fin n → W) :
    frobSq (smooth k A w) ≤ 1 := by
  have hs := (smooth_psd k hk A hA w).nonneg
  have htr := smooth_trace k hk hsum A ht w
  apply Balanced.Swap.small_frob zero_le_one hs _ htr
  rw [one_smul]
  exact Balanced.Swap.psd_le_one hs htr

end Kernel

variable [Fintype X] [Fintype Y] (G : Gadget X Y)

def mass (w : Fin n → Latent X Y) := ∏ i, μ G (w i)

lemma mass_nn (w : Fin n → Latent X Y) : 0 ≤ mass G w :=
  prod_nonneg fun i _ => μ_nn G (w i)

variable [Regular G]

lemma mass_total [Nonempty X] [Nonempty Y] :
    (∑ w : Fin n → Latent X Y, mass G w) = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun _ : Fin n => μ G)]
  simp only [μ_total, prod_const_one]

lemma mass_twist (t : Word n) (w : Fin n → Latent X Y) : mass G (twist t w) = mass G w := by
  refine prod_congr rfl fun i _ => ?_
  cases ht : t i <;> simp [twist, ht, μ_swap]

lemma sum_twist (t : Word n) (f : (Fin n → Latent X Y) → ℝ) :
    (∑ w, mass G w * f (twist t w)) = ∑ w, mass G w * f w := by
  refine Fintype.sum_equiv (Function.Involutive.toPerm _ (twist_involutive t)) _ _ ?_
  intro w
  change mass G w * f (twist t w) = mass G (twist t w) * f (twist t w)
  rw [mass_twist]

theorem fiber_word (z : Word n) (x : Fin n → X) (y : Fin n → Y) :
    (∑ w, mass G w * (∏ i, postX G (w i) (x i)) *
      ∏ i, postY G (twist z w i) (y i)) =
      unif (Fin n → X) * unif (Fin n → Y) * ∏ i, G.dens (z i) (x i) (y i) := by
  simp only [mass, twist, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i w =>
    μ G w * postX G w (x i) * postY G (if z i then σ w else w) (y i))]
  simp only [fiber_one, prod_mul_distrib, unif_word]

private lemma trace_smooth (a : W → X → ℝ) (b : W → Y → ℝ)
    (A : (Fin n → X) → Mat (Fin r)) (B : (Fin n → Y) → Mat (Fin r))
    (v w : Fin n → W) :
    (smooth a A v * smooth b B w).trace =
     ∑ x, ∑ y, (∏ i, a (v i) (x i)) * (∏ i, b (w i) (y i)) * (A x * B y).trace := by
  rw [smooth, smooth, Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_assoc]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem profile_smooth (A : (Fin n → X) → Mat (Fin r))
    (B : (Fin n → Y) → Mat (Fin r)) (z : Word n) :
    profile G (fun x y => (A x * B y).trace) z =
      ∑ w, mass G w * (smooth (postX G) A w * smooth (postY G) B (twist z w)).trace := by
  simp only [profile, ← unif_mean, trace_smooth, Finset.mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [← mul_assoc, ← sum_mul, fiber_word]
  ring

end Arbitrary.Sparse
