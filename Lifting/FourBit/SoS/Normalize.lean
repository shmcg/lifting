module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Normalization of positive semidefinite factorizations by determinant maximization. -/

@[expose] public section

open scoped MatrixOrder Matrix.Norms.L2Operator
open Matrix Filter Topology Finset
namespace SOSLift

private lemma estimate_slope {n : ℕ} {x : ℝ}
    (h : ∀ t : ℝ, 0 < t → 1 + t * x ≤ (1+t)^n) : x ≤ n := by
  let g := fun t : ℝ => ∑ i ∈ range n, (1+t)^i
  have hg : Continuous g := continuous_finsetSum _ fun i _ =>
    (continuous_const.add continuous_id).pow i
  have hi : g 0 = n := by simp [g]
  rw [← hi]
  apply ge_of_tendsto (hg.continuousWithinAt (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  apply le_of_mul_le_mul_right _ hp
  have h' := geom_sum_mul (1+t) n
  change x * t ≤ (∑ i ∈ range n, (1+t)^i) * t
  rw [show 1+t-1 = t by ring] at h'
  linarith [h t hp]

variable {R : Type} [Fintype R] [DecidableEq R]
private lemma det_cap {H : Matrix R R ℝ} (h : H.PosSemidef)
    (hb : ∀ t : ℝ, 0 < t → (1+t • H).det ≤ (1+t)^Fintype.card R) :
    H ≤ (Fintype.card R : ℝ) • (1 : Matrix R R ℝ) := by
  let U : Matrix R R ℝ := h.isHermitian.eigenvectorUnitary
  let d := h.isHermitian.eigenvalues
  have hu : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp
    h.isHermitian.eigenvectorUnitary.2
  have hs : H = U * diagonal d * Uᴴ := h.isHermitian.spectral_theorem
  have he : ∀ i, d i ≤ (Fintype.card R : ℝ) := by
    intro i
    apply estimate_slope
    intro t ht
    have hd : U * diagonal (fun j => 1+t*d j) * Uᴴ = 1 + t • H := by
      rw [← Matrix.diagonal_add (fun _ : R => (1 : ℝ)) (fun j => t*d j),
        show diagonal (fun j => t*d j) = t • diagonal d from Matrix.diagonal_smul t d,
        diagonal_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hu,
        Matrix.mul_smul, Matrix.smul_mul, ← hs]
    have heq : (1+t • H).det = ∏ j, (1+t*d j) := by
      rw [← hd, det_mul, det_mul, det_diagonal, mul_right_comm, ← det_mul, hu, det_one, one_mul]
    refine le_trans ?_ (hb t ht)
    rw [heq, ← Finset.mul_prod_erase _ _ (mem_univ i)]
    have hp : ∀ j, 1 ≤ 1+t*d j := fun j =>
      le_add_of_nonneg_right (mul_nonneg ht.le (h.eigenvalues_nonneg j))
    apply le_mul_of_one_le_right (zero_le_one.trans (hp i))
    simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀
      (s := univ.erase i) (f := fun _ : R => (1 : ℝ)) (g := fun j => 1+t*d j)
      (fun _ _ => zero_le_one) (fun j _ => hp j)
  have hp : (diagonal (fun i => (Fintype.card R : ℝ) - d i)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (he i)
  have hm := hp.mul_mul_conjTranspose_same U
  have hh : diagonal (fun _ : R => (Fintype.card R : ℝ)) = (Fintype.card R : ℝ) • (1 : Matrix R R ℝ) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr 1
    funext i
    simp
  rw [← Matrix.diagonal_sub (fun _ : R => (Fintype.card R : ℝ)) d, hh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, hu, ← hs] at hm
  exact Matrix.le_iff.mpr hm

variable {X B : Type} [Fintype X] [Nonempty X]

omit [Fintype X] [Nonempty X] in
private lemma cap_whiten {A : X → Matrix R R ℝ} {D P : Matrix R R ℝ}
    (hD : D ∈ convexHull ℝ (Set.range A)) (hp : IsUnit P.det)
    (he : D = Pᴴ * P) (hm : IsMaxOn Matrix.det (convexHull ℝ (Set.range A)) D)
    (hA : ∀ x, (A x).PosSemidef) (x : X) :
    P⁻¹ᴴ * A x * P⁻¹ ≤ (Fintype.card R : ℝ) • (1 : Matrix R R ℝ) := by
  have hn : P⁻¹ᴴ * D * P⁻¹ = 1 := by
    rw [he, ← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_nonsing_inv _ hp,
      conjTranspose_one, Matrix.one_mul, Matrix.mul_nonsing_inv _ hp]
  apply det_cap ((hA x).conjTranspose_mul_mul_same _)
  intro t ht
  have htp : 0 < 1+t := by positivity
  have hmem : (1+t)⁻¹ • (D + t • A x) ∈ convexHull ℝ (Set.range A) := by
    rw [smul_add, smul_smul]
    apply convex_convexHull ℝ _ hD (subset_convexHull ℝ _ (Set.mem_range_self x))
      (by positivity) (by positivity)
    field_simp
  have hdet : ((1+t)⁻¹ • (D + t • A x)).det ≤ D.det := hm hmem
  rw [Matrix.det_smul, inv_pow, inv_mul_le_iff₀ (by positivity)] at hdet
  have hbb : 1 + t • (P⁻¹ᴴ * A x * P⁻¹) = P⁻¹ᴴ * (D + t • A x) * P⁻¹ := by
    rw [Matrix.mul_add, Matrix.add_mul, hn, Matrix.mul_smul, Matrix.smul_mul]
  have hc : 0 ≤ (P⁻¹ᴴ).det * (P⁻¹).det := by
    simp only [det_conjTranspose, star_trivial]
    exact mul_self_nonneg _
  have he1 := congrArg Matrix.det hn
  rw [det_mul, det_mul, det_one] at he1
  rw [hbb, det_mul, det_mul, mul_right_comm]
  refine (mul_le_mul_of_nonneg_left hdet hc).trans_eq ?_
  rw [mul_left_comm, mul_right_comm _ (P⁻¹).det, he1, mul_one]

omit [Nonempty X] in
private lemma whiten (A : X → Matrix R R ℝ) (F : B → Matrix R R ℝ) {L : ℝ}
    (hA : ∀ x, (A x).PosSemidef)
    (hM : ∀ x b, (A x * F b).trace ≤ L)
    (hpd : ∃ D ∈ convexHull ℝ (Set.range A), D.PosDef) :
    ∃ P : Matrix R R ℝ, IsUnit P.det ∧
      (∀ x, P⁻¹ᴴ * A x * P⁻¹ ≤ (Fintype.card R : ℝ) • (1 : Matrix R R ℝ)) ∧
      (∀ b, (P * F b * Pᴴ).trace ≤ L) := by
  obtain ⟨D₀,hd₀,hp₀⟩ := hpd
  obtain ⟨D,hd,hm⟩ := ((Set.finite_range A).isCompact_convexHull ℝ).exists_isMaxOn
    ⟨D₀,hd₀⟩ (continuous_id.matrix_det.continuousOn)
  have hs : D.PosSemidef ∧ ∀ b, (D * F b).trace ≤ L := by
    let s := {Z : Matrix R R ℝ | Z.PosSemidef ∧ ∀ b, (Z * F b).trace ≤ L}
    have hsub : Set.range A ⊆ s := by rintro _ ⟨x,rfl⟩; exact ⟨hA _,hM _⟩
    have hc : Convex ℝ s := by
      intro U hu V hv a b ha hb hab
      refine ⟨(hu.1.smul ha).add (hv.1.smul hb), fun i => ?_⟩
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add,
        trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
      refine (add_le_add (mul_le_mul_of_nonneg_left (hu.2 i) ha)
        (mul_le_mul_of_nonneg_left (hv.2 i) hb)).trans_eq ?_
      rw [← add_mul, hab, one_mul]
    exact convexHull_min hsub hc hd
  have hpos : D.PosDef := hs.1.posDef_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr
      (lt_of_lt_of_le hp₀.det_pos (hm hd₀)).ne'))
  let P := CFC.sqrt D
  have hp : IsUnit P := (CFC.isUnit_sqrt_iff _ hpos.posSemidef.nonneg).mpr hpos.isUnit
  have he : D = Pᴴ * P := by
    rw [(CFC.sqrt_nonneg D).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self D hpos.posSemidef.nonneg]
  have hpu := (Matrix.isUnit_iff_isUnit_det P).mp hp
  refine ⟨P,hpu,cap_whiten hd hpu he hm hA,fun b => ?_⟩
  rw [trace_mul_cycle, ← he]
  exact hs.2 b

variable [Nonempty R]
omit [Nonempty X] in
theorem normalize_PD (A : X → Matrix R R ℝ) (F : B → Matrix R R ℝ) {L : ℝ}
    (hA : ∀ x, (A x).PosSemidef) (hF : ∀ b, (F b).PosSemidef)
    (hM : ∀ x b, (A x * F b).trace ≤ L)
    (hpd : ∃ D ∈ convexHull ℝ (Set.range A), D.PosDef) :
    ∃ A' : X → Matrix R R ℝ, ∃ F' : B → Matrix R R ℝ,
      (∀ x, (A' x).PosSemidef) ∧ (∀ b, (F' b).PosSemidef) ∧
      (∀ x, A' x ≤ 1) ∧ (∀ b, (F' b).trace ≤ Fintype.card R * L) ∧
      (∀ x b, (A' x * F' b).trace = (A x * F b).trace) := by
  obtain ⟨P,hp,ha,hf⟩ := whiten A F hA hM hpd
  let r : ℝ := Fintype.card R
  have hr : 0 < r := by unfold r; positivity
  refine ⟨fun x => r⁻¹ • (P⁻¹ᴴ * A x * P⁻¹), fun b => r • (P * F b * Pᴴ),
    fun x => ((hA x).conjTranspose_mul_mul_same _).smul (inv_nonneg.mpr hr.le),
    fun b => ((hF b).mul_mul_conjTranspose_same _).smul hr.le, ?_, ?_, ?_⟩
  · intro x
    have h := (Matrix.le_iff.mp (ha x)).smul (inv_nonneg.mpr hr.le)
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h
    exact Matrix.le_iff.mpr h
  · intro b
    rw [trace_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hf b) hr.le
  · intro x b
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr.ne',
      one_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_right _ _ hp, trace_mul_cycle]
    simp only [← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.nonsing_inv_mul _ hp,
      conjTranspose_one, Matrix.one_mul]

/- Complete a PSD matrix by adding the orthogonal projector onto its kernel. -/
omit [Nonempty R] in
private lemma completion (S : Matrix R R ℝ) (hs : S.PosSemidef) :
    ∃ K : Matrix R R ℝ, K.PosSemidef ∧ K * K = K ∧ S * K = 0 ∧ (S + K).PosDef := by
  let U : Matrix R R ℝ := hs.isHermitian.eigenvectorUnitary
  let d := hs.isHermitian.eigenvalues
  let p := fun i => if d i = 0 then (1 : ℝ) else 0
  have hu : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp
    hs.isHermitian.eigenvectorUnitary.2
  have hv : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp
    hs.isHermitian.eigenvectorUnitary.2
  have he : S = U * diagonal d * Uᴴ := hs.isHermitian.spectral_theorem
  have hp : (diagonal p).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    unfold p
    split <;> simp
  have mult (f g : R → ℝ) :
      (U * diagonal f * Uᴴ) * (U * diagonal g * Uᴴ) =
      U * diagonal (fun i => f i * g i) * Uᴴ := by
    rw [← diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hv, Matrix.one_mul]
  refine ⟨_,hp.mul_mul_conjTranspose_same U,?_,?_,?_⟩
  · rw [mult]
    have eq : (fun i => p i * p i) = p := by funext i; unfold p; split <;> simp
    rw [eq]
  · rw [he, mult]
    have eq : (fun i => d i * p i) = fun _ => (0 : ℝ) := by
      funext i; unfold p; split
      · simp [show d i = 0 by assumption]
      · exact mul_zero _
    rw [eq, diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
  · rw [he, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    have hpos : (diagonal fun i => d i + p i).PosDef := by
      apply posDef_diagonal_iff.mpr
      intro i
      have hd : 0 ≤ d i := hs.eigenvalues_nonneg i
      unfold p
      split
      · linarith
      · simpa using lt_of_le_of_ne hd (Ne.symm (by assumption))
    apply ((hpos.posSemidef.mul_mul_conjTranspose_same U).posDef_iff_isUnit).mpr
    rw [Matrix.isUnit_iff_isUnit_det, det_mul, det_mul, mul_right_comm, ← det_mul, hu, det_one, one_mul]
    exact isUnit_iff_ne_zero.mpr hpos.det_pos.ne'

omit [Nonempty R] in
private lemma null_mul {H S K : Matrix R R ℝ}
    (hH : H.PosSemidef) (h : H ≤ S) (hz : S * K = 0) : H * K = 0 := by
  have h' := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same K
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Kᴴ S K, hz, Matrix.mul_zero] at h'
  have hzero : Kᴴ * H * K = 0 := le_antisymm (Matrix.le_iff.mpr h')
    (hH.conjTranspose_mul_mul_same K).nonneg
  obtain ⟨D,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, ← conjTranspose_mul,
    Matrix.mul_assoc, Matrix.conjTranspose_mul_self_eq_zero] at hzero
  rw [Matrix.mul_assoc, hzero, Matrix.mul_zero]

omit [Nonempty R] in
/-- Normalize arbitrary real PSD factors, including a singular common range. -/
theorem normalize_PSD (A : X → Matrix R R ℝ) (F : B → Matrix R R ℝ) {L : ℝ}
    (hA : ∀ x, (A x).PosSemidef) (hF : ∀ b, (F b).PosSemidef)
    (hM : ∀ x b, (A x * F b).trace ≤ L) :
    ∃ A' : X → Matrix R R ℝ, ∃ F' : B → Matrix R R ℝ,
      (∀ x, (A' x).PosSemidef) ∧ (∀ b, (F' b).PosSemidef) ∧
      (∀ x, A' x ≤ 1) ∧ (∀ b, (F' b).trace ≤ Fintype.card R * L) ∧
      (∀ x b, (A' x * F' b).trace = (A x * F b).trace) := by
  rcases isEmpty_or_nonempty R with hR | hR
  · refine ⟨A,F,hA,hF,fun x => le_of_eq (Subsingleton.elim _ _),?_,fun _ _ => rfl⟩
    intro b
    simp [Matrix.trace]
  let S := ∑ x, A x
  have hn : ∀ x ∈ univ, 0 ≤ A x := fun x _ => (hA x).nonneg
  obtain ⟨K,hK,hKK,hSK,hpos⟩ := completion S (Matrix.nonneg_iff_posSemidef.mp (sum_nonneg hn))
  have hAK (x : X) := null_mul (hA x) (single_le_sum hn (mem_univ x)) hSK
  have hKA (x : X) : K * A x = 0 := by
    simpa only [conjTranspose_mul, hK.isHermitian.eq, (hA x).isHermitian.eq,
      conjTranspose_zero] using congrArg Matrix.conjTranspose (hAK x)
  let c : ℝ := (Fintype.card X : ℝ)⁻¹
  have hc : 0 < c := by unfold c; positivity
  let Y := fun x => A x + c • K
  let G := fun b => (1-K) * F b * (1-K)ᴴ
  have hY (x : X) : (Y x).PosSemidef := (hA x).add (hK.smul hc.le)
  have hG (b : B) : (G b).PosSemidef := (hF b).mul_mul_conjTranspose_same _
  have heq (x : X) (b : B) : (Y x * G b).trace = (A x * F b).trace := by
    unfold Y G
    rw [trace_mul_cycle', conjTranspose_sub, conjTranspose_one, hK.isHermitian.eq,
      ← Matrix.mul_assoc (A x + c • K), Matrix.add_mul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.mul_one, hAK, sub_zero, Matrix.mul_sub, Matrix.mul_one, hKK,
      sub_self, smul_zero, add_zero, ← Matrix.mul_assoc, Matrix.sub_mul,
      Matrix.one_mul, hKA, sub_zero]
  have hpd : ∃ D ∈ convexHull ℝ (Set.range Y), D.PosDef := by
    have hsum : ∑ _ : X, c = 1 := by
      simp [c, nsmul_eq_mul, mul_inv_cancel₀, Fintype.card_ne_zero]
    refine ⟨∑ x, c • Y x, (convex_convexHull ℝ _).sum_mem (fun _ _ => hc.le)
      hsum (fun x _ => subset_convexHull ℝ _ (Set.mem_range_self x)), ?_⟩
    rw [← Finset.smul_sum]
    unfold Y
    rw [sum_add_distrib, ← Finset.sum_smul, hsum, one_smul]
    exact hpos.smul hc
  obtain ⟨A',F',hA',hF',ha,hf,he⟩ :=
    normalize_PD Y G hY hG (fun x b => (heq x b).trans_le (hM x b)) hpd
  exact ⟨A',F',hA',hF',ha,hf,fun x b => (he x b).trans (heq x b)⟩

end SOSLift
