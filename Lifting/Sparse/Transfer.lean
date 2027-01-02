import Lifting.Sparse.Fiber

/-!
# Fourier error under the latent twist

The Walsh projections of the two sides of a correlation pair only at
matching masks. Weighted Cauchy–Schwarz gives an ℓ₁ Fourier bound whose
constant is independent of the matrix size.
-/

noncomputable section
namespace Arbitrary.Sparse
open Finset
open Balanced (Word fourier chi)
open Balanced.Swap (shift Masks fourier_shift parseval Mat flat rev flat_rev frobSq)
open scoped BigOperators

variable {X Y I : Type} {n r : ℕ} [Fintype X] [Fintype Y] [Fintype I] (G : Gadget X Y)

namespace Transfer

def coeff (U : (Fin n → Latent X Y) → I → ℝ) (w : Fin n → Latent X Y)
    (s : Masks n) (i : I) : ℝ :=
  fourier (fun z => U (twist z w) i) s

def corr (U V : (Fin n → Latent X Y) → I → ℝ) (z : Word n) : ℝ :=
  ∑ w, mass G w * ∑ i, U (twist z w) i * V w i

def energy (U : (Fin n → Latent X Y) → I → ℝ) : ℝ :=
  ∑ w, mass G w * ∑ i, (U w i)^2

private lemma fourier_mix {Ω : Type} [Fintype Ω] (μ : Ω → ℝ)
    (F : Ω → Word n → I → ℝ) (s : Masks n) :
    fourier (fun z => ∑ w, μ w * ∑ i, F w z i) s =
      ∑ w, μ w * ∑ i, fourier (fun z => F w z i) s := by
  simp only [fourier, sum_mul, mul_assoc, expect_sum_comm, mul_expect, mul_sum]

variable [Regular G]

theorem corr_coeff (U V : (Fin n → Latent X Y) → I → ℝ) (s : Masks n) :
    fourier (corr G U V) s = ∑ w, mass G w * ∑ i, coeff U w s i * coeff V w s i := by
  have h0 : fourier (corr G U V) s = ∑ w, mass G w * ∑ i, coeff U w s i * V w i := by
    unfold corr
    rw [fourier_mix (mass G) (fun w z i => U (twist z w) i * V w i)]
    refine sum_congr rfl fun w _ => congrArg (mass G w * ·) (sum_congr rfl fun i _ => ?_)
    simp only [coeff, fourier, expect_mul, mul_right_comm _ (V w i)]
  have tt (z t : Word n) (w : Fin n → Latent X Y) :
      twist z (twist t w) = twist (shift z t) w := by
    rw [twist_twist]
    congr 1
    funext i
    exact Bool.xor_comm _ _
  have h1 (w : Fin n → Latent X Y) (t : Word n) (i : I) :
      coeff U (twist t w) s i = coeff U w s i * chi s t := by
    simp only [coeff, tt]
    exact fourier_shift (fun z => U (twist z w) i) s t
  rw [h0]
  let F := fun w => ∑ i, coeff U w s i * V w i
  calc
    _ = 𝔼 t, ∑ w, mass G w * F (twist t w) := by
      simp_rw [sum_twist G _ F]
      rw [Fintype.expect_const]
    _ = _ := by
      rw [expect_sum_comm]
      refine sum_congr rfl fun w _ => ?_
      simp only [F, h1, ← mul_expect, expect_sum_comm]
      refine congrArg (mass G w * ·) (sum_congr rfl fun i _ => ?_)
      rw [show coeff V w s i = (𝔼 t, V (twist t w) i * chi s t) from rfl]
      rw [mul_expect]
      refine expect_congr rfl fun t _ => ?_
      ring

theorem energy_coeff (U : (Fin n → Latent X Y) → I → ℝ) :
    (∑ w, mass G w * ∑ s, ∑ i, (coeff U w s i)^2) = energy G U := by
  let F := fun w => ∑ i, U w i ^ 2
  calc
    _ = ∑ w, 𝔼 t, mass G w * F (twist t w) := by
      refine sum_congr rfl fun w _ => ?_
      rw [sum_comm]
      simp only [coeff, parseval, F, expect_sum_comm, ← mul_expect]
    _ = _ := by
      rw [← expect_sum_comm]
      simp_rw [sum_twist G _ F]
      rw [Fintype.expect_const]
      rfl

private lemma mixed_cs {W J : Type} [Fintype W] [Fintype J] (μ : W → ℝ)
    (hn : ∀ w, 0 ≤ μ w) (a b : W → J → ℝ) :
    (∑ w, μ w * ∑ j, |a w j * b w j|)^2 ≤
     (∑ w, μ w * ∑ j, a w j ^ 2) * (∑ w, μ w * ∑ j, b w j ^ 2) := by
  have cs := sum_mul_sq_le_sq_mul_sq univ
    (fun p : W × J => √(μ p.1) * |a p.1 p.2|)
    (fun p => √(μ p.1) * |b p.1 p.2|)
  simp only [Fintype.sum_prod_type, mul_mul_mul_comm (√(μ _)) _ (√(μ _)), ← sq (√(μ _)),
    mul_pow, Real.sq_sqrt (hn _), sq_abs, ← mul_sum, ← abs_mul] at cs
  exact cs

theorem fourier_transfer (U V : (Fin n → Latent X Y) → I → ℝ) :
    (∑ s, |fourier (corr G U V) s|)^2 ≤ energy G U * energy G V := by
  have hle : (∑ s, |fourier (corr G U V) s|) ≤
      ∑ w, mass G w * ∑ s, ∑ i, |coeff U w s i * coeff V w s i| := by
    simp_rw [corr_coeff G]
    rw [show (∑ w, mass G w * ∑ s, ∑ i, |coeff U w s i * coeff V w s i|) =
       ∑ s, ∑ w, mass G w * ∑ i, |coeff U w s i * coeff V w s i| by
         simp only [mul_sum]
         rw [sum_comm]]
    refine sum_le_sum fun s _ => (abs_sum_le_sum_abs _ _).trans ?_
    refine sum_le_sum fun w _ => ?_
    rw [abs_mul, abs_of_nonneg (mass_nn G _)]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (mass_nn G _)
  apply (pow_le_pow_left₀ (sum_nonneg fun s _ => abs_nonneg _) hle 2).trans
  rw [← energy_coeff G U, ← energy_coeff G V]
  simpa only [Fintype.sum_prod_type] using mixed_cs (mass G) (mass_nn G)
    (fun w (p : Masks n × I) => coeff U w p.1 p.2)
    (fun w (p : Masks n × I) => coeff V w p.1 p.2)

end Transfer

def pair (U V : (Fin n → Latent X Y) → Mat (Fin r)) (z : Word n) : ℝ :=
  ∑ w, mass G w * (U w * V (twist z w)).trace

variable [Regular G]

theorem pair_bound (U V : (Fin n → Latent X Y) → Mat (Fin r)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : (∑ w, mass G w * frobSq (U w)) ≤ a^2)
    (h2 : (∑ w, mass G w * frobSq (V w)) ≤ b^2) :
    (∑ s, |fourier (pair G U V) s|) ≤ a*b := by
  have hc : Transfer.corr G (fun w => rev (V w)) (fun w => flat (U w)) = pair G U V := by
    funext z
    simp only [Transfer.corr, mul_comm (rev _ _), flat_rev, pair]
  have hv : Transfer.energy G (fun w => rev (V w)) = ∑ w, mass G w * frobSq (V w) := by
    refine sum_congr rfl fun w _ => congrArg (mass G w * ·) ?_
    simp only [Fintype.sum_prod_type, rev, frobSq]
    rw [sum_comm]
  have hu : Transfer.energy G (fun w => flat (U w)) = ∑ w, mass G w * frobSq (U w) := by
    simp only [Transfer.energy, Fintype.sum_prod_type, flat, frobSq]
  apply le_of_sq_le_sq _ (mul_nonneg ha hb)
  rw [← hc, mul_pow]
  apply (Transfer.fourier_transfer G _ _).trans
  rw [hv, hu, mul_comm]
  exact mul_le_mul h1 h2
    (sum_nonneg fun w _ => mul_nonneg (mass_nn G _)
      (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _)) (sq_nonneg _)

theorem pair_error (U V S T : (Fin n → Latent X Y) → Mat (Fin r)) {a b c e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (h1 : (∑ w, mass G w * frobSq (U w - S w)) ≤ a^2)
    (h2 : (∑ w, mass G w * frobSq (V w - T w)) ≤ b^2)
    (h3 : (∑ w, mass G w * frobSq (V w)) ≤ c^2)
    (h4 : (∑ w, mass G w * frobSq (S w)) ≤ e^2) :
    (∑ s, |fourier (fun z => pair G U V z - pair G S T z) s|) ≤ a*c + b*e := by
  have split (z : Word n) : pair G U V z - pair G S T z =
      pair G (fun w => U w - S w) V z + pair G S (fun w => V w - T w) z := by
    simp only [pair, Matrix.sub_mul, Matrix.trace_sub, mul_sub, sum_sub_distrib]
    ring
  simp_rw [split]
  rw [mul_comm b e]
  apply le_trans _ (add_le_add (pair_bound G (fun w => U w - S w) V ha hc h1 h3)
    (pair_bound G S (fun w => V w - T w) he hb h4 h2))
  rw [← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  simp only [fourier, add_mul, expect_add_distrib]
  exact abs_add_le _ _

end Arbitrary.Sparse
