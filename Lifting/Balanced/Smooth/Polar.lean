module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Correcting an approximate square

Real matrices carry the Loewner order. The input frame can be rectangular.
The correction is pointwise. It is performed before the next flag cut.
The final lemma bounds the variance of the first step in each attempt.
-/

namespace SmoothLift.Polar

open Matrix
open scoped MatrixOrder

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
variable {δ : ℝ}

omit [DecidableEq n] in
/-- Congruence preserves Loewner order. -/
theorem sandwich {S T : Matrix n n ℝ} (h : S ≤ T) (B : Matrix n n ℝ) :
    Bᴴ * S * B ≤ Bᴴ * T * B := by
  rw [Matrix.le_iff] at h ⊢
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using h.conjTranspose_mul_mul_same B

private lemma sq_bound {R : Matrix n n ℝ} (hR : 0 ≤ R)
    (hle : R ≤ δ • (1 : Matrix n n ℝ)) :
    R * R ≤ (δ ^ 2) • (1 : Matrix n n ℝ) := by
  let Iδ := δ • (1 : Matrix n n ℝ)
  have h₁ : 0 ≤ Iδ - R := sub_nonneg.mpr hle
  have h₂ : 0 ≤ Iδ + R := add_nonneg (hR.trans hle) hR
  have eq : Iδ * R = R * Iδ := by
    simp only [Iδ, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hcom : Commute (Iδ - R) (Iδ + R) := by
    change (Iδ - R) * (Iδ + R) = (Iδ + R) * (Iδ - R)
    rw [sub_mul, mul_add, mul_add, add_mul, mul_sub, mul_sub, eq]
    abel
  have hmul : 0 ≤ (Iδ - R) * (Iδ + R) := hcom.mul_nonneg h₁ h₂
  have hsq : Iδ * Iδ = (δ ^ 2) • (1 : Matrix n n ℝ) := by
    simp only [Iδ, Matrix.smul_mul, Matrix.one_mul, smul_smul, pow_two]
  rw [sub_mul, mul_add, mul_add, eq, hsq] at hmul
  apply sub_nonneg.mp
  convert hmul using 1
  abel

/-- The squared distance from the positive square root to the identity is
bounded by the squared defect of the original contraction. -/
theorem sqrt_defect {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (hlo : (1 - δ) • (1 : Matrix n n ℝ) ≤ P * P)
    (hhi : P * P ≤ 1) :
    (1 - P)ᴴ * (1 - P) ≤ (δ ^ 2) • (1 : Matrix n n ℝ) := by
  have hsub : 1 - P * P ≤ δ • (1 : Matrix n n ℝ) := by
    rw [sub_smul, one_smul] at hlo
    exact sub_le_comm.mp hlo
  refine le_trans ?_ (sq_bound (sub_nonneg.mpr hhi) hsub)
  have hPP : (P * P).PosSemidef := by
    simpa only [hP.isHermitian.eq] using posSemidef_conjTranspose_mul_self P
  have hpos := ((hP.add hP).add hPP).conjTranspose_mul_mul_same (1 - P)
  rw [← Matrix.nonneg_iff_posSemidef, conjTranspose_sub, conjTranspose_one,
    hP.isHermitian.eq] at hpos
  rw [conjTranspose_sub, conjTranspose_one, hP.isHermitian.eq]
  apply sub_nonneg.mp
  convert hpos using 1
  noncomm_ring

omit [DecidableEq n] in
private lemma gram_mul (F : Matrix m n ℝ) (B : Matrix n n ℝ) :
    (F * B)ᴴ * (F * B) = Bᴴ * (Fᴴ * F) * B := by
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private lemma isometry_mul {W : Matrix m n ℝ} (hw : Wᴴ * W = 1)
    (B : Matrix n n ℝ) : (W * B)ᴴ * (W * B) = Bᴴ * B := by
  rw [gram_mul, hw, Matrix.mul_one]

/-- Given a contraction with Gram matrix at least (1-δ)I, correct to an
isometry with squared error at most δ²I. -/
theorem correct_identity (D : Matrix m n ℝ) (hδ : δ < 1)
    (hlo : (1 - δ) • (1 : Matrix n n ℝ) ≤ Dᴴ * D)
    (hhi : Dᴴ * D ≤ 1) :
    ∃ W : Matrix m n ℝ, Wᴴ * W = 1 ∧
      (W - D)ᴴ * (W - D) ≤ (δ ^ 2) • (1 : Matrix n n ℝ) := by
  have hD : (Dᴴ * D).PosDef := by
    have hi : ((1 - δ) • (1 : Matrix n n ℝ)).PosDef :=
      PosDef.one.smul (sub_pos.mpr hδ)
    simpa only [add_sub_cancel] using hi.add_posSemidef (Matrix.le_iff.mp hlo)
  let P := CFC.sqrt (Dᴴ * D)
  have hp : P.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.sqrt _ hD.isStrictlyPositive)
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hp.isUnit
  have hsq : P * P = Dᴴ * D := CFC.sqrt_mul_sqrt_self _ hD.posSemidef.nonneg
  let W := D * P⁻¹
  have hW : Wᴴ * W = 1 := by
    unfold W
    rw [gram_mul, ← hsq, conjTranspose_nonsing_inv, hp.isHermitian.eq,
      Matrix.nonsing_inv_mul_cancel_left _ _ hd, Matrix.mul_nonsing_inv _ hd]
  have hWD : W * P = D := Matrix.nonsing_inv_mul_cancel_right _ _ hd
  have hdiff : W - D = W * (1 - P) := by
    rw [Matrix.mul_sub, Matrix.mul_one, hWD]
  refine ⟨W, hW, ?_⟩
  rw [hdiff, isometry_mul hW]
  exact sqrt_defect hp.posSemidef (hsq.symm ▸ hlo) (hsq.symm ▸ hhi)

/-- Polar correction for an arbitrary positive definite target, with
the same relative error in the squared distance as for the identity. -/
theorem correct (F : Matrix m n ℝ) {S : Matrix n n ℝ} (hs : S.PosDef)
    (hδ : δ < 1) (hlo : (1 - δ) • S ≤ Fᴴ * F) (hhi : Fᴴ * F ≤ S) :
    ∃ V : Matrix m n ℝ, Vᴴ * V = S ∧
      (V - F)ᴴ * (V - F) ≤ (δ ^ 2) • S := by
  let B := CFC.sqrt S
  have hB : IsUnit B := (CFC.isUnit_sqrt_iff _ hs.posSemidef.nonneg).mpr hs.isUnit
  have heq : S = Bᴴ * B := by
    rw [(CFC.sqrt_nonneg S).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self S hs.posSemidef.nonneg]
  have hd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have norm : B⁻¹ᴴ * S * B⁻¹ = 1 := by
    rw [heq, ← gram_mul, Matrix.mul_nonsing_inv _ hd, conjTranspose_one, Matrix.one_mul]
  let D := F * B⁻¹
  have hDlo : (1 - δ) • (1 : Matrix n n ℝ) ≤ Dᴴ * D := by
    have h := sandwich hlo (B⁻¹)
    rw [Matrix.mul_smul, Matrix.smul_mul, norm, ← gram_mul] at h
    exact h
  have hDhi : Dᴴ * D ≤ 1 := by
    have h := sandwich hhi (B⁻¹)
    rw [norm, ← gram_mul] at h
    exact h
  obtain ⟨W, hw, hdiff⟩ := correct_identity D hδ hDlo hDhi
  refine ⟨W * B, (isometry_mul hw B).trans heq.symm, ?_⟩
  have hDB : D * B = F := Matrix.nonsing_inv_mul_cancel_right _ _ hd
  have h := sandwich hdiff B
  rw [← gram_mul, Matrix.sub_mul, hDB, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, ← heq] at h
  exact h


/-- Attach a constant square root of the scalar floor. -/
noncomputable def pad (F : Matrix m n ℝ) (η : ℝ) : Matrix (m ⊕ n) n ℝ :=
  Matrix.of (Sum.elim (fun i => F i) (fun i => (Real.sqrt η • (1 : Matrix n n ℝ)) i))

lemma gram_pad (F : Matrix m n ℝ) {η : ℝ} (hη : 0 ≤ η) :
    (pad F η)ᴴ * pad F η = Fᴴ * F + η • (1 : Matrix n n ℝ) := by
  let B := Real.sqrt η • (1 : Matrix n n ℝ)
  have heq : (pad F η)ᴴ * pad F η = Fᴴ * F + Bᴴ * B := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
      Fintype.sum_sum_type, pad, B, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  rw [heq]
  simp only [B, conjTranspose_smul, conjTranspose_one, star_trivial, Matrix.smul_mul,
    Matrix.one_mul, smul_smul, Real.mul_self_sqrt hη]

/-- The error bound after stopping can be converted to a purely relative bound
by raising the target and the frame's Gram matrix by the same amount. -/
theorem regularize {F : Matrix m n ℝ} {S : Matrix n n ℝ} (hs : 0 ≤ S)
    {η : ℝ} (hη : 0 < η)
    (hlo : 0 ≤ S - Fᴴ * F)
    (hhi : S - Fᴴ * F ≤ δ • S + (δ * η) • (1 : Matrix n n ℝ)) :
    (S + η • (1 : Matrix n n ℝ)).PosDef ∧
    (1 - δ) • (S + η • (1 : Matrix n n ℝ)) ≤ (pad F η)ᴴ * pad F η ∧
    (pad F η)ᴴ * pad F η ≤ S + η • (1 : Matrix n n ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [add_comm]
    exact (PosDef.one.smul hη).add_posSemidef hs.posSemidef
  rw [gram_pad F hη.le, sub_smul, one_smul, smul_add, smul_smul]
  constructor
  · rw [sub_le_comm, add_sub_add_right_eq_sub]
    exact hhi
  · exact add_le_add_left (sub_nonneg.mp hlo) _

omit [DecidableEq n] [Fintype n] in
/-- Squared triangle inequality, in Loewner order. -/
theorem gram_add (A B : Matrix m n ℝ) :
    (A + B)ᴴ * (A + B) ≤ Aᴴ * A + Aᴴ * A + (Bᴴ * B + Bᴴ * B) := by
  rw [Matrix.le_iff]
  have he : Aᴴ * A + Aᴴ * A + (Bᴴ * B + Bᴴ * B) - (A + B)ᴴ * (A + B) =
      (A - B)ᴴ * (A - B) := by
    simp only [conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [he]
  exact posSemidef_conjTranspose_mul_self _

/-- A cut may have any output row dimensions. The retained block C and
discarded block R are linear, and together conserve the propagated Gram
matrix. This proves the quadratic improvement (6) for every such split. -/
theorem correct_step {α p q : Type*} [Fintype p] [Fintype q]
    (K : (α → Matrix n n ℝ) →ₗ[ℝ] Matrix n n ℝ) (hK : Monotone K)
    (C : (α → Matrix m n ℝ) →ₗ[ℝ] Matrix p n ℝ)
    (R : (α → Matrix m n ℝ) →ₗ[ℝ] Matrix q n ℝ)
    (hsplit : ∀ G, K (fun x => (G x)ᴴ * G x) = (C G)ᴴ * C G + (R G)ᴴ * R G)
    (S : α → Matrix n n ℝ) (F : α → Matrix m n ℝ)
    (hs : ∀ x, (S x).PosDef)
    (hδ : δ < 1)
    (hlo : ∀ x, (1 - δ) • S x ≤ (F x)ᴴ * F x)
    (hhi : ∀ x, (F x)ᴴ * F x ≤ S x)
    (hsmall : (R F)ᴴ * R F ≤ (δ ^ 2) • K S) :
    ∃ V : α → Matrix m n ℝ, (∀ x, (V x)ᴴ * V x = S x) ∧
      0 ≤ K S - (C V)ᴴ * C V ∧ K S - (C V)ᴴ * C V ≤ (4 * δ ^ 2) • K S := by
  choose V he hd using fun x => correct (F x) (hs x) hδ (hlo x) (hhi x)
  have hV := hsplit V
  rw [show (fun x => (V x)ᴴ * V x) = S from funext he] at hV
  have hres : K S - (C V)ᴴ * C V = (R V)ᴴ * R V := by
    rw [hV, add_sub_cancel_left]
  have htail : (R (V - F))ᴴ * R (V - F) ≤ (δ ^ 2) • K S := by
    have hemono : (fun x => ((V - F) x)ᴴ * (V - F) x) ≤ (δ ^ 2) • S :=
      fun x => hd x
    have h := hK hemono
    rw [hsplit, map_smul] at h
    exact le_trans (le_add_of_nonneg_left (posSemidef_conjTranspose_mul_self _).nonneg) h
  refine ⟨V, he, ?_⟩
  rw [hres]
  refine ⟨(posSemidef_conjTranspose_mul_self _).nonneg, ?_⟩
  have hsum := (gram_add (R (V-F)) (R F)).trans
    (add_le_add (add_le_add htail htail) (add_le_add hsmall hsmall))
  rw [← map_add, sub_add_cancel] at hsum
  refine hsum.trans_eq ?_
  module


/-- The chord inequality for a positive matrix with bounded square. -/
private lemma chord {B : Matrix n n ℝ} (hb : B.PosSemidef)
    {t : ℝ} (ht : 0 < t) (hu : B * B ≤ t^2 • (1 : Matrix n n ℝ)) :
    B * B ≤ t • B := by
  let T := t • (1 : Matrix n n ℝ)
  have he : T * B = B * T := by
    simp only [T, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hc : Commute (T+B) (T-B) := by
    change (T+B)*(T-B) = (T-B)*(T+B)
    rw [add_mul, mul_sub, mul_sub, sub_mul, mul_add, mul_add, he]
    abel
  have hu' : 0 ≤ (T+B) * (T-B) := by
    have hsq : T * T = (t^2) • (1 : Matrix n n ℝ) := by
      simp only [T, Matrix.smul_mul, Matrix.one_mul, smul_smul, pow_two]
    rw [add_mul, mul_sub, mul_sub, he, hsq]
    convert sub_nonneg.mpr hu using 1
    abel
  have hp : (T + B).PosDef := (PosDef.one.smul ht).add_posSemidef hb
  have hp' := hp.posSemidef.nonneg
  have hk : 0 ≤ (T+B)*(T-B)*(T+B) :=
    ((Commute.refl (T+B)).mul_left hc.symm).mul_nonneg hu' hp'
  have hd : IsUnit (T+B).det := (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
  have hrel := hk.posSemidef.conjTranspose_mul_mul_same ((T+B)⁻¹)
  rw [conjTranspose_nonsing_inv, hp.isHermitian.eq, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ hd, Matrix.mul_nonsing_inv_cancel_right _ _ hd] at hrel
  have hc' : Commute (T-B) B := by
    change (T-B)*B = B*(T-B)
    rw [sub_mul, mul_sub, he]
  have hh := hc'.mul_nonneg hrel.nonneg hb.nonneg
  rw [sub_mul, show T * B = t • B by simp [T]] at hh
  exact sub_nonneg.mp hh

private lemma parabola {D : Matrix n n ℝ} (hd : D.PosSemidef) (t : ℝ) :
    t • D - D * D ≤ (t^2 / 4) • (1 : Matrix n n ℝ) := by
  let B := (t / 2) • (1 : Matrix n n ℝ)
  have hb : Bᴴ = B := by simp [B]
  have hp := (posSemidef_conjTranspose_mul_self (B - D)).nonneg
  rw [conjTranspose_sub, hb, hd.isHermitian.eq, sub_mul, mul_sub, mul_sub] at hp
  apply sub_nonneg.mp
  convert hp using 1
  simp only [B, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  module

variable {α : Type*} [Fintype α]

/-- First child of a restart. For an arbitrary conditional law w, the
discarded Gram matrix lies between zero and one quarter of the input cap.
The parameter t is the square root of the cap. -/
theorem first_variance_positive (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (P : α → Matrix n n ℝ) (hp : ∀ x, 0 ≤ P x)
    {t : ℝ} (ht : 0 < t) (hu : ∀ x, P x ≤ (t^2) • (1 : Matrix n n ℝ)) :
    let D := ∑ x, w x • CFC.sqrt (P x)
    let Q := ∑ x, w x • P x
    0 ≤ Q - Dᴴ * D ∧ Q - Dᴴ * D ≤ Q ∧ Q - Dᴴ * D ≤ (t^2 / 4) • (1 : Matrix n n ℝ) := by
  let B := fun x => CFC.sqrt (P x)
  have hB (x : α) : 0 ≤ B x := CFC.sqrt_nonneg _
  have hf (x : α) : B x * B x = P x := CFC.sqrt_mul_sqrt_self _ (hp x)
  let D := ∑ x, w x • B x
  have hd : D.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg
    (fun x _ => ((hB x).posSemidef.smul (hw x)).nonneg))
  change 0 ≤ _ - Dᴴ * D ∧ _ - Dᴴ * D ≤ _ ∧ _ - Dᴴ * D ≤ _
  rw [hd.isHermitian.eq]
  refine ⟨?_, ?_, ?_⟩
  · have hh (x : α) : 0 ≤ w x • (P x - B x * D - (D * B x - D * D)) := by
      have hm := (posSemidef_conjTranspose_mul_self (B x - D)).smul (hw x)
      rw [conjTranspose_sub, (hB x).posSemidef.isHermitian.eq, hd.isHermitian.eq,
        sub_mul, mul_sub, mul_sub, hf] at hm
      exact hm.nonneg
    have hsum := Finset.sum_nonneg (s := Finset.univ) fun x _ => hh x
    simp only [smul_sub, Finset.sum_sub_distrib] at hsum
    have ha : ∑ x, w x • (B x * D) = D * D := by
      simp_rw [← Matrix.smul_mul, ← Matrix.sum_mul]
      rfl
    have hb : ∑ x, w x • (D * B x) = D * D := by
      simp_rw [← Matrix.mul_smul, ← Matrix.mul_sum]
      rfl
    have hc : ∑ x, w x • (D * D) = D * D := by
      rw [← Finset.sum_smul, h1, one_smul]
    rwa [ha, hb, hc, sub_self, sub_zero] at hsum
  · apply sub_le_self
    simpa only [hd.isHermitian.eq] using (posSemidef_conjTranspose_mul_self D).nonneg
  · refine le_trans (sub_le_sub ?_ (le_refl (D*D))) (parabola hd t)
    change ∑ x, w x • P x ≤ t • ∑ x, w x • B x
    rw [Finset.smul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [smul_comm t]
    have hch := chord (hB x).posSemidef ht ((hf x).trans_le (hu x))
    rw [hf] at hch
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hch).smul (hw x)


/-- Uniform conditional variance estimate with an arbitrary nonnegative cap. -/
theorem first_variance (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (P : α → Matrix n n ℝ) (hp : ∀ x, 0 ≤ P x)
    {M : ℝ} (hM : 0 ≤ M) (hu : ∀ x, P x ≤ M • (1 : Matrix n n ℝ)) :
    let D := ∑ x, w x • CFC.sqrt (P x)
    let Q := ∑ x, w x • P x
    0 ≤ Q - Dᴴ * D ∧ Q - Dᴴ * D ≤ Q ∧ Q - Dᴴ * D ≤ (M / 4) • (1 : Matrix n n ℝ) := by
  rcases hM.eq_or_lt with h | h
  · subst M
    have he (x : α) : P x = 0 := le_antisymm (by simpa using hu x) (hp x)
    simp [he]
  · have hsq := Real.sq_sqrt h.le
    simpa only [hsq] using first_variance_positive w hw h1 P hp
      (Real.sqrt_pos.mpr h) (by simpa only [hsq] using hu)

end SmoothLift.Polar
