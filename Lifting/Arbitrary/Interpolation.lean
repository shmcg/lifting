import Lifting.Arbitrary.Noise
import Lifting.Arbitrary.Fiber
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
Fix d interpolation nodes, independently of n. The expected value of a
degree-<d function at noise rate t is determined by its values at these
nodes. Continuity of the d interpolation weights then gives a single
positive noise rate that works for every bounded approximant on every cube.
-/
noncomputable section
open Finset
open Balanced (Word fourier chi)
open Balanced.Swap (DegreeLT)
namespace Arbitrary
namespace Interpolation
variable {d n : ℕ}

def node (i : Fin d) : ℝ := (i.val : ℝ) / ((d : ℝ)+1)

lemma node_mem (i : Fin d) : 0 ≤ node i ∧ node i ≤ 1 := by
  unfold node
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  have h : (i.val : ℝ) < (d : ℝ) := by exact_mod_cast i.isLt
  linarith

lemma inject : Function.Injective (@node d) := by
  intro i j h
  unfold node at h
  have he := (div_left_inj₀ (by positivity : (d : ℝ)+1 ≠ 0)).mp h
  exact Fin.ext (by exact_mod_cast he)

def weight (i : Fin d) (t : ℝ) :=
  Polynomial.eval (1-2*t) (Lagrange.basis univ node i)

lemma powers (t : ℝ) {k : ℕ} (hk : k < d) :
    (1-2*t)^k = ∑ i : Fin d, (node i)^k * weight i t := by
  have h := Lagrange.eq_interpolate (s := univ) (v := @node d)
      (f := (Polynomial.X : Polynomial ℝ)^k) inject.injOn
      (by simpa [Polynomial.degree_X_pow] using hk)
  have he := congrArg (Polynomial.eval (1-2*t)) h
  simpa only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, weight] using he

theorem formula (b : Bool) (t : ℝ) {q : Word n → ℝ} (hq : DegreeLT d q) :
    noiseAt b t q = ∑ i : Fin d, noiseAt b ((1-node i)/2) q * weight i t := by
  simp only [noise_fourier, sum_mul]
  rw [sum_comm (s := univ (α := Fin d))]
  apply sum_congr rfl
  intro s _
  by_cases hs : s.card < d
  · have he (i : Fin d) : 1-2*((1-node i)/2) = node i := by ring
    simp_rw [he]
    rw [powers t hs, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  · simp [high_zero hq s (le_of_not_gt hs)]

lemma small_weights (d : ℕ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (∑ i : Fin d, |weight i 0 - weight i t|) < 1/32 := by
  let D (t : ℝ) := ∑ i : Fin d, |weight i 0 - weight i t|
  have hd : Continuous D := by
    refine continuous_finsetSum _ fun i _ => ?_
    have hw : Continuous (weight i) :=
      (Lagrange.basis univ node i).continuous.comp
        (show Continuous (fun t : ℝ => 1-2*t) by fun_prop)
    exact (continuous_const.sub hw).abs
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hd.continuousAt (x := 0)) (1/32) (by norm_num)
  let t := min δ 1 / 2
  have ht : 0 < t := by unfold t; positivity
  have ht₁ : t < 1 := by unfold t; linarith [min_le_right δ (1:ℝ)]
  have htδ : t < δ := by unfold t; linarith [min_le_left δ (1:ℝ)]
  have hz : D 0 = 0 := by simp [D]
  have he := h (x := t) (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht])
  rw [Real.dist_eq, hz, sub_zero] at he
  exact ⟨t,ht,ht₁,(le_abs_self (D t)).trans_lt he⟩

theorem small_drift (d : ℕ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ (b : Bool) {n : ℕ} (q : Word n → ℝ),
      DegreeLT d q → (∀ z, |q z| ≤ 2) → |q (fun _ => b) - noiseAt b t q| ≤ 1/16 := by
  obtain ⟨t,ht,ht',hs⟩ := small_weights d
  refine ⟨t,ht,ht',?_⟩
  intro b n q hq h
  rw [← noise_zero b q, formula b 0 hq, formula b t hq, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ i : Fin d, 2 * |weight i 0 - weight i t|) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    rw [← mul_sub, abs_mul]
    have hi := node_mem i
    exact mul_le_mul_of_nonneg_right (noise_bound b (by linarith) (by linarith) q h) (abs_nonneg _)
  · rw [← mul_sum]
    linarith

end Interpolation

theorem stable_of_low {X Y : Type} [Fintype X] [Fintype Y] {G : Gadget X Y}
    (h : Low G) : Stable G := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨t,ht,ht',hs⟩ := Interpolation.small_drift d
  refine ⟨t,ht,ht',?_⟩
  intro b n u v hu hv
  let f := profile G (fun x y => u x * v y)
  obtain ⟨q,hq,herr⟩ := hd n u v hu hv
  change ∀ z, |f z - q z| ≤ 1/64 at herr
  have hb (z : Word n) : |q z| ≤ 2 := by
    have hf : |f z| ≤ 1 := rect_bound G hu hv z
    have h₁ := abs_le.mp hf
    have h₂ := abs_le.mp (herr z)
    apply abs_le.mpr; constructor <;> linarith
  have hq' := abs_le.mp (hs b q hq hb)
  have he := noise_bound b ht.le ht'.le (fun z => f z - q z) herr
  have he' : noiseAt b t (fun z => f z - q z) = noiseAt b t f - noiseAt b t q := by
    simp only [noiseAt,sub_mul,expect_sub_distrib]
  rw [he'] at he
  have h₁ := abs_le.mp he
  have h₂ := abs_le.mp (herr (fun _ => b))
  change |f (fun _ => b) - noiseAt b t f| ≤ 1/8
  apply abs_le.mpr; constructor <;> linarith

end Arbitrary
