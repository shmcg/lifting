import Lifting.Arbitrary.Expansion
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The rank form of signed recovery follows from an orthonormal basis
of the column space. No singular value decomposition is needed. -/
noncomputable section
namespace Arbitrary.Signed
open Balanced (weightedMass fourier)
open Finset
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y]

omit [Fintype Y] in
private lemma orthogonal_factorization (M : Matrix X Y ℝ) :
    ∃ (u : Fin M.rank → X → ℝ) (v : Fin M.rank → Y → ℝ),
      (∀ x y, M x y = ∑ i, u i x * v i y) ∧
      (∀ i, ∑ x, u i x ^ 2 = 1) ∧
      (∀ y, ∑ i, v i y ^ 2 = ∑ x, M x y ^ 2) := by
  classical
  let e := (WithLp.linearEquiv 2 ℝ (X → ℝ)).symm
  let V := (Submodule.span ℝ (Set.range M.col)).map e.toLinearMap
  have hr : Module.finrank ℝ V = M.rank :=
    (e.finrank_map_eq _).trans M.finrank_span_range_col
  rw [← hr]
  let c (y : Y) : V :=
    ⟨e (M.col y), M.col y, Submodule.subset_span (Set.mem_range_self y), rfl⟩
  let B := stdOrthonormalBasis ℝ V
  let f := e.symm.toLinearMap.comp V.subtype
  have hs (w : V) : ∑ x, (f w x)^2 = ‖w‖^2 := by
    change (∑ x, (w.val.ofLp x)^2) = ‖w.val‖^2
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hc (y : Y) : f (c y) = M.col y := e.symm_apply_apply _
  refine ⟨fun i => f (B i), fun i y => (B.repr (c y)).ofLp i, ?_, ?_, ?_⟩
  · intro x y
    have h := congrArg f (B.sum_repr (c y))
    rw [map_sum, hc] at h
    simp only [map_smul] at h
    have hx := congrFun h.symm x
    rw [Finset.sum_apply] at hx
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using!
      hx
  · intro i
    rw [hs, B.norm_eq_one, one_pow]
  · intro y
    have he := hs (c y)
    rw [hc, ← B.repr.norm_map, EuclideanSpace.norm_sq_eq] at he
    simpa only [Real.norm_eq_abs, sq_abs] using! he.symm


variable {n : ℕ} {G : Gadget X Y} {l : ℝ}

theorem recovery
    (hl : 0 ≤ l) (hs : SignedRecovery G l) {ι : Type} [Fintype ι]
    (M : (Fin n → X) → (Fin n → Y) → ℝ)
    (u : ι → (Fin n → X) → ℝ) (v : ι → (Fin n → Y) → ℝ)
    (h : ∀ x y, M x y = ∑ i, u i x * v i y) :
    weightedMass l (profile G M) ≤
      ∑ i, √(𝔼 x, u i x ^ 2) * √(𝔼 y, v i y ^ 2) := by
  refine le_trans ?_ (sum_le_sum (s := univ) (fun i _ => hs n (u i) (v i)))
  simp only [weightedMass, fourier, profile, h, sum_mul, expect_sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_nonneg hl _)

/-- The Hilbert factorization form of the estimate. -/
theorem factor_bound (hl : 0 ≤ l) (hs : SignedRecovery G l) {ι : Type} [Fintype ι]
    (M : (Fin n → X) → (Fin n → Y) → ℝ)
    (u : ι → (Fin n → X) → ℝ) (v : ι → (Fin n → Y) → ℝ)
    (h : ∀ x y, M x y = ∑ i, u i x * v i y) :
    weightedMass l (profile G M) ≤
      √(𝔼 x, ∑ i, u i x ^ 2) * √(𝔼 y, ∑ i, v i y ^ 2) := by
  rw [expect_sum_comm, expect_sum_comm]
  exact (recovery hl hs M u v h).trans (Real.sum_sqrt_mul_sqrt_le univ
    (fun i => expect_nonneg (fun _ _ => sq_nonneg _))
    (fun i => expect_nonneg (fun _ _ => sq_nonneg _)))

/-- Taking the infimum over all such bounds yields the γ₂ estimate. -/
theorem gamma_bound [Nonempty X] [Nonempty Y] (hl : 0 ≤ l) (hs : SignedRecovery G l) {ι : Type} [Fintype ι]
    (M : (Fin n → X) → (Fin n → Y) → ℝ)
    (u : ι → (Fin n → X) → ℝ) (v : ι → (Fin n → Y) → ℝ)
    (h : ∀ x y, M x y = ∑ i, u i x * v i y)
    {A B : ℝ} (hu : ∀ x, ∑ i, u i x ^ 2 ≤ A) (hv : ∀ y, ∑ i, v i y ^ 2 ≤ B) :
    weightedMass l (profile G M) ≤ √A * √B := by
  apply (factor_bound hl hs M u v h).trans
  exact mul_le_mul (Real.sqrt_le_sqrt (expect_le univ_nonempty fun x _ => hu x))
    (Real.sqrt_le_sqrt (expect_le univ_nonempty fun y _ => hv y))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Signed recovery in terms of ordinary real rank and RMS entry size. -/
theorem matrix_bound (hl : 0 ≤ l) (hs : SignedRecovery G l)
    (M : Matrix (Fin n → X) (Fin n → Y) ℝ) :
    weightedMass l (profile G M) ≤
      √(M.rank : ℝ) * √(𝔼 x, 𝔼 y, M x y ^ 2) := by
  obtain ⟨u,v,h,hu,hv⟩ := orthogonal_factorization M
  apply (factor_bound hl hs M u v h).trans
  rw [expect_sum_comm]
  simp_rw [Fintype.expect_eq_sum_div_card, hu, hv]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div]
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [sum_comm]
  exact le_of_eq (by ring)

end Arbitrary.Signed

