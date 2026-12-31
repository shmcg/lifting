import Lifting.Arbitrary.Expansion

/-! Rank form of positive recovery. The index type may be empty. Choosing
a shortest nonnegative factorization makes its cardinal the nonnegative rank. -/
noncomputable section
namespace Arbitrary.Positive
open Finset Balanced.Positive
open Balanced (fourier)
open scoped BigOperators

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι] {n : ℕ} {p r B : ℝ}

def entryNorm (p : ℝ) (M : X → Y → ℝ) : ℝ :=
  (𝔼 x, 𝔼 y, |M x y| ^ p) ^ (1/p)

private lemma norm_power (hp : 1 < p) (u : X → ℝ) :
    (normp p u)^p = 𝔼 x, |u x| ^ p := by
  rw [normp, one_div]
  exact Real.rpow_inv_rpow (expect_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    (by linarith)

/-- The loss in the number of factors only occurs in applying Hölder to
their norms. Nonnegativity controls the sum of their p-th powers pointwise. -/
theorem price_le (hp : 1 < p) (M : X → Y → ℝ) (u : ι → X → ℝ) (v : ι → Y → ℝ)
    (hu : ∀ i x, 0 ≤ u i x) (hv : ∀ i y, 0 ≤ v i y)
    (h : ∀ x y, M x y = ∑ i, u i x * v i y) :
    (∑ i, normp p (u i) * normp p (v i)) ≤
      (Fintype.card ι : ℝ) ^ (1 - 1/p) * entryNorm p M := by
  let c i := normp p (u i) * normp p (v i)
  have hc (i : ι) : 0 ≤ c i := mul_nonneg (np_nn _ _) (np_nn _ _)
  have hm : (∑ i, c i ^ p) ≤ 𝔼 x, 𝔼 y, |M x y| ^ p := by
    have he (i : ι) : c i ^ p = 𝔼 x, 𝔼 y, |u i x * v i y| ^ p := by
      unfold c
      rw [Real.mul_rpow (np_nn _ _) (np_nn _ _),
        norm_power hp, norm_power hp, expect_mul]
      simp only [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_expect]
    simp_rw [he]
    rw [← expect_sum_comm]
    apply expect_le_expect
    intro x _
    rw [← expect_sum_comm]
    apply expect_le_expect
    intro y _
    have nn (i : ι) : 0 ≤ u i x * v i y := mul_nonneg (hu i x) (hv i y)
    rw [h, abs_of_nonneg (sum_nonneg (fun i _ => nn i))]
    simp_rw [abs_of_nonneg (nn _)]
    exact Real.sum_rpow_le_rpow_sum univ (fun i _ => nn i) hp.le
  have hp' : 0 < p := by linarith
  have H := (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (f := c) univ hp.le
    (fun i _ => hc i)).trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have J := Real.rpow_le_rpow (Real.rpow_nonneg (sum_nonneg fun i _ => hc i) _) H
    (show 0 ≤ 1/p by positivity)
  rw [← Real.rpow_mul (sum_nonneg fun i _ => hc i), mul_one_div_cancel hp'.ne',
    Real.rpow_one, card_univ, Real.mul_rpow (by positivity)
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (by positivity : 0 ≤ (Fintype.card ι : ℝ)),
    show (p-1)*(1/p) = 1-1/p by field_simp] at J
  exact J

variable {G : Gadget X Y}

theorem matrix_expansion (hp : 1 < p) (H : PositiveRecovery G r p)
    (M : (Fin n → X) → (Fin n → Y) → ℝ)
    (u : ι → (Fin n → X) → ℝ) (v : ι → (Fin n → Y) → ℝ)
    (hu : ∀ i x, 0 ≤ u i x) (hv : ∀ i y, 0 ≤ v i y)
    (h : ∀ x y, M x y = ∑ i, u i x * v i y) :
    Nonempty (Expansion r ((Fintype.card ι : ℝ)^(1-1/p) * entryNorm p M) (profile G M)) := by
  obtain ⟨E⟩ := H n M u v hu hv h
  exact ⟨⟨E.I,E.fin,E.s,E.c,E.nn,E.eq,fun z =>
    (E.price z).trans (price_le hp M u v hu hv h)⟩⟩

theorem matrix_conical (hp : 1 < p) (hr : 1 < r) (hB : 0 < B) (H : ConicalRecovery G r p B)
    (d : ℕ) (M : (Fin n → X) → (Fin n → Y) → ℝ)
    (u : ι → (Fin n → X) → ℝ) (v : ι → (Fin n → Y) → ℝ)
    (hu : ∀ i x, 0 ≤ u i x) (hv : ∀ i y, 0 ≤ v i y)
    (h : ∀ x y, M x y = ∑ i, u i x * v i y) :
    ∃ q, Conical d q ∧ (∑ s, |fourier (fun z => profile G M z - q z) s|) ≤
      B/r^d * ((Fintype.card ι : ℝ)^(1-1/p) * entryNorm p M) := by
  obtain ⟨q,hq,hq'⟩ := H n d M u v hu hv h
  have : 0 < r := by linarith
  exact ⟨q,hq,hq'.trans (mul_le_mul_of_nonneg_left (price_le hp M u v hu hv h) (by positivity))⟩

end Arbitrary.Positive
