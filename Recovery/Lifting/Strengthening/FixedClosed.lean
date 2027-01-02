import Lifting.Strengthening.FixedFormulation

/-! Closedness of the cone of PSD certificates on a finite family of PSD
assignment slacks. Arbitrary linear projections of the PSD cone need not be
closed. Here positivity bounds every entry of the simultaneous products of
square roots, which range over a closed linear subspace. -/
noncomputable section
namespace Arbitrary.Fixed
open Finset Matrix Filter Topology
open scoped BigOperators MatrixOrder
variable {X R : Type} [Fintype X] [Fintype R]

private def sums (p : (X → R → R → ℝ) × ℝ) (x : X) : ℝ :=
  (∑ i, ∑ j, (p.1 x i j)^2) + p.2

omit [Fintype X] in
private lemma sums_continuous : Continuous (sums (X := X) (R := R)) := by
  apply continuous_pi
  intro x
  unfold sums
  refine Continuous.add ?_ continuous_snd
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have h₁ : Continuous (fun p : (X → R → R → ℝ) × ℝ => p.1 x) :=
    (continuous_apply x).comp continuous_fst
  have h₂ : Continuous (fun p : (X → R → R → ℝ) × ℝ => p.1 x i) :=
    (continuous_apply i).comp h₁
  exact ((continuous_apply j).comp h₂).pow 2

omit [Fintype X] in
private lemma bounds {w : X → R → R → ℝ} {η K : ℝ} (hη : 0 ≤ η)
    (hb : ∀ x, sums (w,η) x ≤ K) (x : X) :
    η ≤ K ∧ ∀ i j, -K-1 ≤ w x i j ∧ w x i j ≤ K+1 := by
  have h : (∑ i, ∑ j, (w x i j)^2) + η ≤ K := hb x
  have h₀ (i : R) : 0 ≤ ∑ j, (w x i j)^2 := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨(le_add_of_nonneg_left (sum_nonneg fun i _ => h₀ i)).trans h, ?_⟩
  intro i j
  have h₁ : (w x i j)^2 ≤ ∑ j, (w x i j)^2 :=
    single_le_sum (fun _ _ => sq_nonneg _) (mem_univ j)
  have h₂ := single_le_sum (fun k _ => h₀ k) (mem_univ i)
  constructor <;> nlinarith [sq_nonneg (w x i j - 1),sq_nonneg (w x i j + 1)]

private lemma closed_sums [Nonempty X] (T : Matrix R R ℝ →ₗ[ℝ] (X → R → R → ℝ)) :
    IsClosed {v : X → ℝ | ∃ (Z : Matrix R R ℝ) (η : ℝ), 0 ≤ η ∧ v = sums (T Z,η)} := by
  refine IsSeqClosed.isClosed fun f v hf hv => ?_
  let K := ‖v‖ + 1
  have he : ∀ᶠ n in atTop, ∀ x, f n x ≤ K := by
    filter_upwards [hv.norm.eventually (gt_mem_nhds (show ‖v‖ < K by unfold K; linarith))]
      with n hn
    intro x
    exact (le_abs_self _).trans ((norm_le_pi_norm (f n) x).trans (le_of_lt hn))
  let B : Set (X → R → R → ℝ) := Set.Icc (fun _ _ _ => -K-1) (fun _ _ _ => K+1)
  let C := (B ∩ (LinearMap.range T : Set (X → R → R → ℝ))) ×ˢ Set.Icc 0 K
  have hC : IsCompact C := by
    have hB : IsCompact B := isCompact_Icc
    exact (hB.inter_right (LinearMap.range T).isClosed_of_finiteDimensional).prod isCompact_Icc
  have hl : v ∈ sums '' C := by
    apply (hC.image sums_continuous).isClosed.mem_of_tendsto hv
    filter_upwards [he] with n hn
    obtain ⟨Z,η,hη,hZ⟩ := hf n
    rw [hZ] at hn
    have hb := bounds hη hn
    refine ⟨(T Z,η),⟨⟨⟨?_,?_⟩,⟨Z,rfl⟩⟩,hη,(hb (Classical.arbitrary X)).1⟩,hZ.symm⟩
    · exact fun x i j => ((hb x).2 i j).1
    · exact fun x i j => ((hb x).2 i j).2
  obtain ⟨⟨w,η⟩,⟨⟨_,⟨Z,hZ⟩⟩,hη,_⟩,rfl⟩ := hl
  refine ⟨Z,η,hη,?_⟩
  change T Z = w at hZ
  rw [hZ]

private def products (D : X → Matrix R R ℝ) : Matrix R R ℝ →ₗ[ℝ] (X → R → R → ℝ) where
  toFun Z x i j := (D x * Z) i j
  map_add' Z W := by
    funext x i j
    simp [Matrix.mul_add]
  map_smul' a Z := by
    funext x i j
    simp [Matrix.mul_smul]

omit [Fintype X] in
private lemma trace_sums (D : X → Matrix R R ℝ) (Z : Matrix R R ℝ) (η : ℝ) (x : X) :
    ((D x)ᴴ * D x * (Z * Zᴴ)).trace + η = sums (products D Z, η) x := by
  have h : ((D x)ᴴ * D x * (Z * Zᴴ)).trace = (D x * Z * (D x * Z)ᴴ).trace := by
    rw [conjTranspose_mul,Matrix.mul_assoc (D x)ᴴ,trace_mul_comm (D x)ᴴ]
    simp only [Matrix.mul_assoc]
  rw [h]
  simp only [sums, products, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, conjTranspose_apply, star_trivial, sq]

variable [DecidableEq R] [Nonempty X]

private lemma root_factor (A : Matrix R R ℝ) (hA : A.PosSemidef) :
    ∃ D : Matrix R R ℝ, A = Dᴴ * D := by
  obtain ⟨D,hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr hA)
  exact ⟨D,hD⟩

theorem closed_psd_image (A : X → Matrix R R ℝ) (hA : ∀ x, (A x).PosSemidef) :
    IsClosed {v : X → ℝ | ∃ (B : Matrix R R ℝ) (η : ℝ), B.PosSemidef ∧ 0 ≤ η ∧
      ∀ x, v x = (A x * B).trace + η} := by
  choose D hD using fun x => root_factor (A x) (hA x)
  convert closed_sums (products D) using 1
  ext v
  constructor
  · rintro ⟨B,η,hB,hη,hv⟩
    obtain ⟨Z,rfl⟩ := root_factor B hB
    refine ⟨Zᴴ,η,hη,?_⟩
    funext x
    rw [hv,hD,← trace_sums,conjTranspose_conjTranspose]
  · rintro ⟨Z,η,hη,rfl⟩
    refine ⟨Z * Zᴴ,η,posSemidef_self_mul_conjTranspose Z,hη,?_⟩
    intro x
    rw [hD,trace_sums]

end Arbitrary.Fixed
