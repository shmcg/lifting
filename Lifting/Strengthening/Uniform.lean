import Lifting.Strengthening.UniformComplex
import Lifting.Strengthening.UniformConical

/-! Quantitative uniform obstructions. A jump at scale 1/√n in the interior
or 1/n at an endpoint forces degree Ω(√n) and conical width Ω(n). -/
noncomputable section
namespace Arbitrary.Uniform
open Finset
open scoped BigOperators
open Balanced (Word chi fourier)
open Balanced.Swap (DegreeLT)
open Balanced.Positive (Conical)
variable {n d : ℕ} {f q : Word n → ℝ}

def Hard (C : ℝ) {n : ℕ} (f : Word n → ℝ) : Prop :=
  ∀ (d : ℕ) (q : Word n → ℝ), (∀ z, |f z - q z| ≤ 1/64) →
    (DegreeLT (d+1) q → (n:ℝ) ≤ C * (d:ℝ)^2) ∧ (Conical d q → (n:ℝ) ≤ C*d)

lemma profile_abs {X Y : Type} [Fintype X] [Fintype Y]
    (G : Gadget X Y) {n : ℕ} {u : (Fin n → X) → ℝ} {v : (Fin n → Y) → ℝ}
    (hu : ∀ x, u x = 0 ∨ u x = 1) (hv : ∀ y, v y = 0 ∨ v y = 1) (z : Word n) :
    |profile G (fun x y => u x * v y) z| ≤ 1 := by
  let W (x : Fin n → X) (y : Fin n → Y) := ∏ i, G.dens (z i) (x i) (y i)
  have hn (x y) : 0 ≤ W x y := prod_nonneg fun i _ => G.dens_nonneg _ _ _
  have hone : (𝔼 x, 𝔼 y, W x y) = 1 := by
    unfold W
    have hy (x : Fin n → X) : (𝔼 y : Fin n → Y, ∏ i, G.dens (z i) (x i) (y i)) =
        ∏ i, 𝔼 y, G.dens (z i) (x i) y :=
      Balanced.Signed.tensorMean (fun i y => G.dens (z i) (x i) y)
    simp_rw [hy]
    rw [Balanced.Signed.tensorMean (fun i x => 𝔼 y, G.dens (z i) x y)]
    exact prod_eq_one fun i _ => G.dens_mean _
  have hm (x y) : 0 ≤ u x * v y ∧ u x * v y ≤ 1 := by
    rcases hu x with h|h <;> rcases hv y with j|j <;> norm_num [h,j]
  change |𝔼 x, 𝔼 y, u x * v y * W x y| ≤ 1
  rw [abs_of_nonneg (expect_nonneg fun x _ => expect_nonneg fun y _ =>
      mul_nonneg (hm x y).1 (hn x y)), ← hone]
  exact expect_le_expect fun x _ => expect_le_expect fun y _ =>
    mul_le_of_le_one_left (hn x y) (hm x y).2

private lemma transfer (b : Bool) (happ : ∀ z, |f z - q z| ≤ 1/64)
    {t : ℝ} (hl : 0 ≤ t) (hr : t ≤ 1) :
    |noiseAt b t f - noiseAt b t q| ≤ 1/64 := by
  simpa only [noiseAt,sub_mul,expect_sub_distrib] using
    noise_bound b hl hr (fun z => f z - q z) happ

private lemma cap (b : Bool) (hf : ∀ z, |f z| ≤ 1) (happ : ∀ z, |f z - q z| ≤ 1/64)
    {t : ℝ} (hl : 0 ≤ t) (hr : t ≤ 1) : |noiseAt b t q| ≤ 65/64 := by
  apply noise_bound b hl hr
  intro z
  have h := abs_le.mp (hf z)
  have h' := abs_le.mp (happ z)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma chord_test (b : Bool) (A : ℝ)
    (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hc : (n:ℝ)*‖z-w‖^2 ≤ 16*A)
    (hf : ∀ x, |f x| ≤ 1) (happ : ∀ x, |f x - q x| ≤ 1/64) (hd : DegreeLT (d+1) q)
    (hj : 1/16 ≤ noiseAt b ((1-z.re)/2) q - noiseAt b ((1-w.re)/2) q) :
    (n:ℝ) ≤ (10000000*A)*(d:ℝ)^2 := by
  let P (r : ℝ) := noiseAt b ((1-r)/2) q
  let c (s : Finset (Fin n)) := fourier q s * chi s (fun _ => b)
  let k (s : Finset (Fin n)) := min s.card d
  have he (r : ℝ) : P r = ∑ s, c s * r^(k s) := by
    unfold P
    rw [noise_fourier, show 1-2*((1-r)/2) = r from by ring]
    apply sum_congr rfl
    intro s _
    unfold c k
    rcases le_or_gt s.card d with h|h
    · rw [min_eq_left h, mul_assoc]
    · simp [high_zero hd s h]
  have hb (r : ℝ) (hr : |r| ≤ 1) : |P r| ≤ 2 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hr
    exact (cap b hf happ (t := (1-r)/2) (by linarith) (by linarith)).trans (by norm_num)
  have hq := chord c k (fun s => min_le_right s.card d) P he hb z w hz hw
  have h1 : (1:ℝ)/16 ≤ 18 * d * ‖z-w‖ :=
    hj.trans ((le_abs_self _).trans hq)
  have h2 := pow_le_pow_left₀ (by norm_num) h1 2
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) n)
  have h4 := mul_le_mul_of_nonneg_left hc (sq_nonneg (d:ℝ))
  have h5 : 0 ≤ (n:ℝ) := by positivity
  linarith only [h3,h4,h5]

private def arc (x : ℝ) : ℂ := ⟨x, √(1-x^2)⟩

private lemma arc_unit {r : ℝ} (h : r^2 ≤ 1) : ‖arc r‖ = 1 := by
  have ht : ‖arc r‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change r*r + √(1-r^2)*√(1-r^2) = 1
    rw [Real.mul_self_sqrt (by linarith)]
    ring
  nlinarith [norm_nonneg (arc r)]

theorem interior (b : Bool) (A : ℝ) {n : ℕ} {f : Word n → ℝ} {h : ℝ}
    (hh : 0 < h) (hh' : h ≤ 1/16) (hscale : (n:ℝ)*h^2 ≤ A)
    (hf : ∀ z, |f z| ≤ 1)
    (hl : noiseAt b (1/2-h) f ≤ 1/4) (hr : 3/4 ≤ noiseAt b (1/2+h) f) :
    Hard (10000000*A) f := by
  intro d q happ
  have h1 := (abs_le.mp (transfer b happ (t := 1/2-h) (by linarith) (by linarith))).1
  have h2 := (abs_le.mp (transfer b happ (t := 1/2+h) (by linarith) (by linarith))).2
  constructor
  · intro hd
    have hz : ‖arc (-(2*h))‖ = 1 := arc_unit (by nlinarith)
    have hw : ‖arc (2*h)‖ = 1 := arc_unit (by nlinarith)
    refine chord_test b A _ _ hz hw ?_ hf happ hd ?_
    · rw [Complex.sq_norm,Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, arc, neg_sq, sub_self, zero_mul, add_zero]
      linarith only [hscale]
    · change 1/16 ≤ noiseAt b ((1- -(2*h))/2) q - noiseAt b ((1-2*h)/2) q
      rw [show (1- -(2*h))/2 = 1/2+h by ring, show (1-2*h)/2 = 1/2-h by ring]
      linarith
  · intro hd
    have hg : 1/256 < (d:ℝ)*h^2 := by
      by_contra! he
      have h3 := (abs_le.mp (cap b hf happ (t := 1/2+3*h) (by linarith) (by linarith))).2
      linarith only [interior_conical b hh hh' he hd,h1,h2,h3,hl,hr]
    linarith only [mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg (α:=ℝ) d),
      mul_le_mul_of_nonneg_left hg.le (Nat.cast_nonneg (α:=ℝ) n), Nat.cast_nonneg (α:=ℝ) n]

theorem endpoint (b : Bool) (A : ℝ) {n : ℕ} {f : Word n → ℝ} {h : ℝ}
    (hh : 0 < h) (hh' : h ≤ 1) (hscale : (n:ℝ)*h ≤ A)
    (hf : ∀ z, |f z| ≤ 1) (hj : 1/8 ≤ noiseAt b 0 f - noiseAt b h f) :
    Hard (10000000*A) f := by
  intro d q happ
  have h1 := (abs_le.mp (transfer b happ (t := 0) le_rfl zero_le_one)).2
  have h2 := (abs_le.mp (transfer b happ hh.le hh')).1
  constructor
  · intro hd
    have hn : (1-2*h)^2 ≤ 1 := by nlinarith
    have hw : ‖arc (1-2*h)‖ = 1 := arc_unit hn
    refine chord_test b A 1 _ norm_one hw ?_ hf happ hd ?_
    · rw [Complex.sq_norm,Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, arc,
        zero_sub, neg_mul_neg, Real.mul_self_sqrt (sub_nonneg.mpr hn)]
      have hp : 0 ≤ (n:ℝ)*h := by positivity
      linarith only [hp,hscale]
    · change 1/16 ≤ noiseAt b ((1-1)/2) q - noiseAt b ((1-(1-2*h))/2) q
      rw [show ((1:ℝ)-1)/2=0 by norm_num, show (1-(1-2*h))/2=h by ring]
      linarith
  · intro hd
    have hg : 1/32 < (d:ℝ)*h := by
      by_contra! he
      have h3 := (abs_le.mp (cap b hf happ (t := 0) le_rfl zero_le_one)).2
      linarith only [endpoint_conical b hh hh' he hd,h1,h2,h3,hj]
    linarith only [mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg (α:=ℝ) d),
      mul_le_mul_of_nonneg_left hg.le (Nat.cast_nonneg (α:=ℝ) n), Nat.cast_nonneg (α:=ℝ) n]

end Arbitrary.Uniform
