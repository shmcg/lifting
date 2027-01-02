module

public import Lifting.Balanced.SOS

@[expose] public section

/-!
# Removing the scalar floor and controlling Gram error

For an exact regularized frame V with VᵀV = U = S + η I, replace V by
V U⁻¹ S *before* the last cut. This suffices even when S is singular.
The two error matrices are positive and sum to η I. In particular
the trace entering the final degree bound is at most tr S.
-/

noncomputable section
namespace Balanced.Swap
open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {R J : Type} [Fintype R] [Fintype J]

def frobSq (A : Matrix J R ℝ) : ℝ := ∑ i, ∑ j, (A i j)^2

lemma frobSq_nonneg (A : Matrix J R ℝ) : 0 ≤ frobSq A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma trace_gram (A : Matrix J R ℝ) : (Aᴴ * A).trace = frobSq A := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, star_trivial,
    frobSq, sq]
  exact sum_comm

lemma trace_mono {A B : Mat R} (h : A ≤ B) : A.trace ≤ B.trace := by
  have h' := (Matrix.le_iff.mp h).trace_nonneg
  rwa [trace_sub, sub_nonneg] at h'

variable [DecidableEq R]

theorem remove_floor {η : ℝ} (hη : 0 < η) {S : Mat R} (hS : 0 ≤ S)
    (V : Matrix J R ℝ) (he : Vᴴ * V = S + η • (1 : Mat R)) :
    ∃ T : Matrix J R ℝ, Tᴴ * T ≤ S ∧ S - Tᴴ * T ≤ η • (1 : Mat R) ∧
      (T - V)ᴴ * (T - V) ≤ η • (1 : Mat R) := by
  let U := S + η • (1 : Mat R)
  have hp : U.PosDef := by
    unfold U
    rw [add_comm]
    exact (PosDef.one.smul hη).add_posSemidef hS.posSemidef
  have hd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hp.isUnit
  let Z := U⁻¹ * S
  have hz : U * Z = S := Matrix.mul_nonsing_inv_cancel_left _ _ hd
  let T := V * Z
  have htv : Vᴴ * T = S := by rw [show T = V * Z from rfl, ← Matrix.mul_assoc, he]; exact hz
  have hvt : Tᴴ * V = S := by
    have h := congrArg Matrix.conjTranspose htv
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hS.posSemidef.isHermitian.eq] at h
    exact h
  have ht : Tᴴ * T = Zᴴ * S := by
    rw [← htv, show T = V * Z from rfl, conjTranspose_mul, Matrix.mul_assoc]
  have ht' : Tᴴ * T = S * Z := by
    rw [← hvt, Matrix.mul_assoc]
  have hpos : 0 ≤ S - Tᴴ * T := by
    have h := (hS.posSemidef.conjTranspose_mul_mul_same (1-Z)).add
      ((posSemidef_conjTranspose_mul_self Z).smul hη.le)
    have haux : Zᴴ * S * Z + η • (Zᴴ * Z) = Tᴴ * T := by
      calc
        _ = Zᴴ * (U * Z) := by simp [U, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = _ := by rw [hz,ht]
    rw [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at h
    have hh : S - Tᴴ * T =
        S - Zᴴ * S - (S * Z - Zᴴ * S * Z) + η • (Zᴴ * Z) := by
      rw [show S - Zᴴ * S - (S * Z - Zᴴ * S * Z) + η • (Zᴴ * Z) =
        S - Zᴴ * S - S * Z + (Zᴴ * S * Z + η • (Zᴴ * Z)) by abel, haux,
        ← ht, ← ht']
      abel
    rw [hh]
    exact h.nonneg
  have hs : S - Tᴴ * T + (T - V)ᴴ * (T - V) = η • (1 : Mat R) := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, htv, hvt, he]
    abel
  refine ⟨T, sub_nonneg.mp hpos, ?_, ?_⟩
  · exact le_trans (le_add_of_nonneg_right (posSemidef_conjTranspose_mul_self _).nonneg)
      hs.le
  · exact le_trans (le_add_of_nonneg_left hpos) hs.le

lemma small_frob {S : Mat R} {δ : ℝ} (hd : 0 ≤ δ) (hS : 0 ≤ S) (hu : S ≤ δ • (1 : Mat R))
    (ht : S.trace ≤ 1) : frobSq S ≤ δ := by
  have hc : Commute (δ • (1 : Mat R) - S) S := by
    change (δ • (1 : Mat R) - S)*S = S*(δ • (1 : Mat R)-S)
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  have h := (hc.mul_nonneg (sub_nonneg.mpr hu) hS).posSemidef.trace_nonneg
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul] at h
  rw [← trace_gram, hS.posSemidef.isHermitian.eq]
  exact (sub_nonneg.mp h).trans (mul_le_of_le_one_right hd ht)


lemma psd_le_one {S : Mat R} (h : 0 ≤ S) (ht : S.trace ≤ 1) : S ≤ 1 := by
  let U : Mat R := h.posSemidef.isHermitian.eigenvectorUnitary
  let d := h.posSemidef.isHermitian.eigenvalues
  have hu : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp
    h.posSemidef.isHermitian.eigenvectorUnitary.2
  have hs : S = U * diagonal d * Uᴴ := h.posSemidef.isHermitian.spectral_theorem
  have hsum : ∑ i, d i ≤ 1 := by
    simpa only [h.posSemidef.isHermitian.trace_eq_sum_eigenvalues,
      Algebra.algebraMap_self_apply] using ht
  have he (i) : d i ≤ 1 :=
    (single_le_sum (f:=d) (fun j _ => h.posSemidef.eigenvalues_nonneg j)
      (mem_univ i)).trans hsum
  have hp : (diagonal (fun i => 1 - d i)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (he i)
  have hm := hp.mul_mul_conjTranspose_same U
  rw [← Matrix.diagonal_sub (fun _ : R => (1:ℝ)) d, diagonal_one, Matrix.mul_sub,
    Matrix.mul_one, Matrix.sub_mul, hu, ← hs] at hm
  exact Matrix.le_iff.mpr hm

omit [DecidableEq R] in
lemma frob_sub (A B : Matrix J R ℝ) :
    frobSq (A-B) ≤ 2*frobSq A + 2*frobSq B := by
  simp only [frobSq, Matrix.sub_apply, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg (A i j + B i j)]

omit [DecidableEq R] in
lemma frob_mul (A B : Matrix J R ℝ) : frobSq (Aᴴ*B) ≤ frobSq A * frobSq B := by
  have eq (X : Matrix J R ℝ) : frobSq X = ∑ i, ∑ k, X k i ^ 2 :=
    Finset.sum_comm
  rw [eq A, eq B, Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial]
  exact sum_mul_sq_le_sq_mul_sq univ (fun k => A k i) (fun k => B k j)

omit [DecidableEq R] in
lemma gram_perturb (S : Mat R) (F H : Matrix J R ℝ) (hu : frobSq F ≤ 1) :
    frobSq (S - Hᴴ * H) ≤ 2*frobSq (S - Fᴴ * F) +
      12*frobSq (F-H) + 8*(frobSq (F-H))^2 := by
  have h := frob_sub F (F-H)
  rw [sub_sub_cancel] at h
  have hd := (frob_sub ((F-H)ᴴ*F) (Hᴴ*(H-F))).trans
    (add_le_add (mul_le_mul_of_nonneg_left (frob_mul _ _) (by norm_num))
      (mul_le_mul_of_nonneg_left (frob_mul _ _) (by norm_num)))
  have hswap {D : Type} [Fintype D] (A B : Matrix D R ℝ) : frobSq (A-B) = frobSq (B-A) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    exact sub_sq_comm (A i j) (B i j)
  rw [show (F-H)ᴴ*F - Hᴴ*(H-F) = Fᴴ*F - Hᴴ*H by
        rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub]; abel,
      hswap H F] at hd
  have ht := frob_sub (S - Fᴴ * F) (Hᴴ * H - Fᴴ * F)
  rw [sub_sub_sub_cancel_right, hswap (Hᴴ*H) (Fᴴ*F)] at ht
  have hn := frobSq_nonneg (F-H)
  linarith [mul_le_mul_of_nonneg_left hu hn, mul_le_mul_of_nonneg_right
    (h.trans (show 2*frobSq F + 2*frobSq (F-H) ≤ 2 + 2*frobSq (F-H) by linarith)) hn]


variable {Ω : Type} [Fintype Ω]

lemma jensen_sq (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (a : Ω → ℝ) :
    (∑ x, p x * a x)^2 ≤ ∑ x, p x * (a x)^2 := by
  have h : (∑ x, p x * a x)^2 ≤ (∑ x, p x) * ∑ x, p x * (a x)^2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun x _ => hp x)
      (fun x _ => mul_nonneg (hp x) (sq_nonneg _)) (by intros; apply le_of_eq; ring)
  rwa [h1,one_mul] at h

omit [DecidableEq R] in
lemma avg_perturb (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (S : Ω → Mat R) (F H : Ω → Matrix J R ℝ)
    {δ E : ℝ} (hF : ∀ x, frobSq (F x) ≤ 1) (hb : ∀ x, frobSq (S x - (F x)ᴴ * F x) ≤ δ)
    (he : ∑ x, p x * frobSq (F x - H x)^2 ≤ E) :
    (∑ x, p x * frobSq (S x - (H x)ᴴ * H x)) ≤ 2*δ + 12*Real.sqrt E + 8*E := by
  let a := fun x => frobSq (F x - H x)
  have hmean : (∑ x, p x * a x) ≤ Real.sqrt E :=
    Real.le_sqrt_of_sq_le ((jensen_sq p hp h1 a).trans he)
  calc
    _ ≤ ∑ x, p x * (2*δ + 12*a x + 8*(a x)^2) := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp x)
      refine (gram_perturb _ _ _ (hF x)).trans ?_
      unfold a
      linarith [hb x]
    _ = 2*δ + 12*(∑ x, p x * a x) + 8*(∑ x, p x * (a x)^2) := by
      simp only [mul_add, sum_add_distrib, mul_left_comm (p _) (12 : ℝ),
        mul_left_comm (p _) (8 : ℝ), ← mul_sum, ← sum_mul, h1, one_mul]
    _ ≤ _ := by
      change (∑ x, p x * a x ^ 2) ≤ E at he
      linarith only [hmean,he]

def stageError (η δ E : ℝ) := 2*(3*η + 2*δ*(1+η)) + 12*Real.sqrt E + 8*E

end Balanced.Swap
