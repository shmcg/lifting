module

public import Lifting.Balanced.InterpTaylor

@[expose] public section

/-! Dimension-free bounds. Dualize at each point against the actual
error vector. Squaring the pointwise envelope then costs only two
geometric series by Cauchy-Schwarz. -/

noncomputable section
open Finset
open scoped Real
namespace Balanced.Interp
variable {I : Type} [Fintype I]

def size (v : I → ℝ) := √(∑ i, (v i)^2)
lemma size_nonneg (v : I → ℝ) : 0 ≤ size v := Real.sqrt_nonneg _
lemma size_sq (v : I → ℝ) : size v ^ 2 = ∑ i, (v i)^2 := by
  rw [size, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]

lemma size_inner (u v : I → ℝ) : |∑ i, u i * v i| ≤ size u * size v := by
  apply le_of_sq_le_sq _ (mul_nonneg (size_nonneg _) (size_nonneg _))
  rw [sq_abs, mul_pow, size_sq, size_sq]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

def envelope (δ : ℝ) (N : ℕ) (U : ℕ → I → ℝ) :=
  ∑ k ∈ range N, size (U k) * Real.exp (4*δ)^k

lemma envelope_nonneg (δ : ℝ) (N : ℕ) (U : ℕ → I → ℝ) : 0 ≤ envelope δ N U :=
  sum_nonneg fun _ _ => mul_nonneg (size_nonneg _) (by positivity)

variable {δ : ℝ} {N : ℕ} {U : ℕ → I → ℝ}
lemma test (hδ : 0 < δ)
    (hu : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∑ i, (∑ k ∈ range N, t^k * U k i)^2 ≤ 1)
    (v : I → ℝ) (d : ℕ) :
    |∑ i, v i * ((∑ k ∈ range N, U k i) - ∑ k ∈ range N, coeff δ d k * U k i)| ≤
      size v * √(envelope δ N U) * ratio δ ^ d * (1 - ratio δ)⁻¹ := by
  let a (k : ℕ) := ∑ i, v i * U k i
  have hlin (b : ℕ → ℝ) :
      (∑ k ∈ range N, a k * b k) = ∑ i, v i * ∑ k ∈ range N, b k * U k i := by
    simp only [a, sum_mul, mul_sum, mul_assoc, mul_comm (U _ _) (b _)]
    rw [sum_comm]

  have hA (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : |∑ k ∈ range N, a k * t^k| ≤ size v := by
    rw [hlin (fun k => t^k)]
    refine (size_inner v _).trans (mul_le_of_le_one_right (size_nonneg _) ?_)
    apply le_of_sq_le_sq _ zero_le_one
    rw [size_sq, one_pow]
    exact hu t ht ht'
  have hB : ∑ k ∈ range N, |a k| * Real.exp (4*δ)^k ≤ size v * envelope δ N U := by
    unfold envelope
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (size_inner _ _) (by positivity)
  have hs := scalar hδ hA hB d
  have he : (∑ k ∈ range N, a k) = ∑ i, v i * ∑ k ∈ range N, U k i := by
    simpa only [mul_one, one_mul] using hlin (fun _ => 1)
  rw [he, hlin _, Real.sqrt_mul (size_nonneg _), ← mul_assoc, Real.mul_self_sqrt (size_nonneg _),
    ← sum_sub_distrib] at hs
  simpa only [mul_sub] using hs


lemma pointwise (hδ : 0 < δ)
    (hu : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∑ i, (∑ k ∈ range N, t^k * U k i)^2 ≤ 1)
    (d : ℕ) :
    (∑ i, ((∑ k ∈ range N, U k i) - ∑ k ∈ range N, coeff δ d k * U k i)^2)^2 ≤
      (envelope δ N U)^2 * (ratio δ ^ d * (1 - ratio δ)⁻¹)^4 := by
  let v (i : I) := (∑ k ∈ range N, U k i) - ∑ k ∈ range N, coeff δ d k * U k i
  let R := ratio δ ^ d * (1 - ratio δ)⁻¹
  have hR : 0 ≤ R := by
    obtain ⟨h0,h1⟩ := ratio_bounds hδ
    unfold R
    exact mul_nonneg (pow_nonneg h0.le _) (inv_nonneg.mpr (sub_nonneg.mpr h1.le))
  have h : size v ≤ √(envelope δ N U) * R := by
    rcases (size_nonneg v).eq_or_lt with hv|hv
    · rw [← hv]; exact mul_nonneg (Real.sqrt_nonneg _) hR
    apply le_of_mul_le_mul_left _ hv
    have hh := (le_abs_self _).trans (test hδ hu v d)
    change ∑ i, v i * v i ≤ _ at hh
    rw [← sq, size_sq]
    simp only [sq, R, mul_assoc] at hh ⊢
    exact hh
  have he : (√(envelope δ N U)) ^ 4 = (envelope δ N U)^2 := by
    rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt (envelope_nonneg _ _ _)]
  have ht := pow_le_pow_left₀ (size_nonneg _) h 4
  rw [mul_pow, he] at ht
  change (∑ i, v i^2)^2 ≤ _
  rw [← size_sq, ← pow_mul]
  exact ht

def geom (δ : ℝ) := (1 - Real.exp (-4*δ))⁻¹
lemma geom_pos (hδ : 0 < δ) : 0 < geom δ := by
  exact inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))

lemma geom_bound (hδ : 0 < δ) (N : ℕ) :
    (∑ k ∈ range N, Real.exp (-4*δ)^k) ≤ geom δ := by
  have hg := hasSum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith : -4*δ < 0))
  exact (hg.summable.sum_le_tsum (range N) (fun i hi => by positivity)).trans_eq hg.tsum_eq

lemma envelope_bound (hδ : 0 < δ) (N : ℕ) (U : ℕ → I → ℝ) :
    (envelope δ N U)^2 ≤
    geom δ * ∑ k ∈ range N, Real.exp (12*δ)^k * (∑ i, U k i^2) := by
  let f (k : ℕ) := Real.exp (-2*δ)^k
  let g (k : ℕ) := Real.exp (6*δ)^k * size (U k)
  have h1 (k : ℕ) : f k * g k = size (U k) * Real.exp (4*δ)^k := by
    unfold f g
    rw [← mul_assoc, ← mul_pow, ← Real.exp_add, show -2*δ + 6*δ = 4*δ by ring, mul_comm]
  have h2 (k : ℕ) : f k ^ 2 = Real.exp (-4*δ)^k := by
    unfold f
    rw [← pow_mul, mul_comm k, pow_mul, sq, ← Real.exp_add, show -2*δ + -2*δ = -4*δ by ring]
  have h3 (k : ℕ) : g k ^ 2 = Real.exp (12*δ)^k * (∑ i, U k i^2) := by
    unfold g
    rw [mul_pow, size_sq, ← pow_mul, mul_comm k, pow_mul, sq, ← Real.exp_add,
      show 6*δ + 6*δ = 12*δ by ring]
  have hh := sum_mul_sq_le_sq_mul_sq (range N) f g
  simp only [h1,h2,h3] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (geom_bound hδ N)
    (sum_nonneg fun _ _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)))


lemma envelope_mean {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ w, 0 ≤ μ w)
    (hδ : 0 < δ) (N : ℕ) (U : ℕ → Ω → I → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ k < N, (∑ w, μ w * ∑ i, U k w i^2) ≤ B * Real.exp (-(16*δ)*k)) :
    (∑ w, μ w * (envelope δ N (fun k => U k w))^2) ≤ geom δ ^ 2 * B := by
  calc
    _ ≤ ∑ w, μ w * (geom δ * ∑ k ∈ range N, Real.exp (12*δ)^k * ∑ i, U k w i^2) :=
      sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (envelope_bound hδ N _) (hμ w)
    _ = geom δ * ∑ k ∈ range N, Real.exp (12*δ)^k * (∑ w, μ w * ∑ i, U k w i^2) := by
      simp only [mul_sum]
      rw [sum_comm]
      simp only [mul_comm, mul_assoc]
    _ ≤ geom δ * ∑ k ∈ range N, Real.exp (-4*δ)^k * B := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (geom_pos hδ).le
      intro k hk
      refine (mul_le_mul_of_nonneg_left (hu k (mem_range.mp hk)) (by positivity :
        0 ≤ Real.exp (12*δ)^k)).trans_eq ?_
      rw [mul_left_comm, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_natCast_mul,
        show (k:ℝ) * (12*δ) + -(16*δ)*k = k * (-4*δ) by ring, mul_comm]
    _ ≤ _ := by
      rw [← sum_mul, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (geom_bound hδ N) hB) (geom_pos hδ).le

end Balanced.Interp

