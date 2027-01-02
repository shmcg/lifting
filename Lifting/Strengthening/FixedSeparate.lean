import Lifting.Strengthening.FixedClosed
import Lifting.Strengthening.FixedAffine
import Mathlib.Analysis.LocallyConvex.Separation

/-! Separation on the finite assignment table. This proves the SDP
factorization without assuming an interior point of the original pencil. -/
noncomputable section
namespace Arbitrary.Fixed
open Matrix Finset
open Balanced (Word)
open scoped MatrixOrder

variable {X R : Type} [Fintype X] [Fintype R]

private lemma separate {S : Set (X → ℝ)} {v : X → ℝ}
    (h0 : 0 ∈ S) (hc : IsClosed S)
    (ha : ∀ u ∈ S, ∀ w ∈ S, u+w ∈ S)
    (hs : ∀ (t : ℝ), 0 ≤ t → ∀ u ∈ S, t • u ∈ S) (hv : v ∉ S) :
    ∃ w : X → ℝ, (∑ x, w x * v x) < 0 ∧ ∀ u ∈ S, 0 ≤ ∑ x, w x * u x := by
  classical
  have hconv : Convex ℝ S := fun u hu z hz a b h₁ h₂ _ =>
    ha _ (hs a h₁ u hu) _ (hs b h₂ z hz)
  obtain ⟨L,r,hr,hL⟩ := geometric_hahn_banach_point_closed hconv hc hv
  have hr0 := hL 0 h0
  rw [map_zero] at hr0
  let w : X → ℝ := fun i => L (Pi.single i 1)
  have he (z : X → ℝ) : (∑ x, w x * z x) = L z := by
    have heq : ∑ x, z x • (Pi.single x 1 : X → ℝ) = z := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv_rhs => rw [← heq, map_sum]
    exact sum_congr rfl fun x _ => by rw [map_smul,smul_eq_mul,mul_comm]
  refine ⟨w,by rw [he]; exact hr.trans hr0,?_⟩
  intro z hz
  rw [he]
  by_contra! h
  have hz' := hL _ (hs (r / L z) (div_nonneg_of_nonpos hr0.le h.le) z hz)
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h.ne] at hz'
  exact lt_irrefl _ hz'


private def certs (A : X → Matrix R R ℝ) : Set (X → ℝ) :=
  {v | ∃ (B : Matrix R R ℝ) (η : ℝ), B.PosSemidef ∧ 0 ≤ η ∧
    ∀ x, v x = (A x * B).trace + η}

omit [Fintype X] in
private lemma certs_add (A : X → Matrix R R ℝ) (u : X → ℝ) (hu : u ∈ certs A)
    (v : X → ℝ) (hv : v ∈ certs A) : u + v ∈ certs A := by
  obtain ⟨B,b,hB,hb,he⟩ := hu
  obtain ⟨D,d,hD,hd,hf⟩ := hv
  refine ⟨B+D,b+d,hB.add hD,add_nonneg hb hd,fun x => ?_⟩
  rw [Pi.add_apply,he,hf,Matrix.mul_add,trace_add]
  ring

omit [Fintype X] in
private lemma certs_scale (A : X → Matrix R R ℝ) (t : ℝ) (ht : 0 ≤ t)
    (u : X → ℝ) (hu : u ∈ certs A) : t • u ∈ certs A := by
  obtain ⟨B,b,hB,hb,he⟩ := hu
  refine ⟨t • B,t*b,hB.smul ht,mul_nonneg ht hb,fun x => ?_⟩
  simp only [Pi.smul_apply,he,smul_eq_mul,mul_add,Matrix.mul_smul,trace_smul]


private lemma dual (A : X → Matrix R R ℝ) (hA : ∀ x, (A x).PosSemidef)
    (w : X → ℝ) (hw : ∀ u ∈ certs A, 0 ≤ ∑ x, w x * u x) :
    (∑ x, w x • A x).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · unfold IsHermitian
    rw [conjTranspose_sum]
    exact sum_congr rfl fun x _ => ((hA x).isHermitian.smul (show IsSelfAdjoint (w x) from star_trivial _))
  · intro z
    let B := vecMulVec z (star z)
    have h := hw (fun x => (A x * B).trace)
      ⟨B,0,posSemidef_vecMulVec_self_star z,le_rfl,fun x => by simp⟩
    rw [dotProduct_comm, ← trace_vecMulVec, ← mul_vecMulVec,Matrix.sum_mul,trace_sum]
    simpa only [Matrix.smul_mul,trace_smul,smul_eq_mul] using h

private lemma column [DecidableEq R] [Nonempty X] (A : X → Matrix R R ℝ)
    (hA : ∀ x, (A x).PosSemidef) (v : X → ℝ)
    (h : ∀ w : X → ℝ, 0 ≤ ∑ x, w x → (∑ x, w x • A x).PosSemidef →
      0 ≤ ∑ x, w x * v x) :
    ∃ (B : Matrix R R ℝ) (η : ℝ), B.PosSemidef ∧ 0 ≤ η ∧
      ∀ x, v x = (A x * B).trace + η := by
  change v ∈ certs A
  by_contra hv
  have h₀ : 0 ∈ certs A := ⟨0,0,PosSemidef.zero,le_rfl,by simp⟩
  obtain ⟨w,hw,hpos⟩ := separate h₀ (closed_psd_image A hA) (certs_add A) (certs_scale A) hv
  have hone : (fun _ => 1) ∈ certs A := ⟨0,1,PosSemidef.zero,zero_le_one,by simp⟩
  have hw' : 0 ≤ ∑ x, w x := by simpa using hpos _ hone
  exact (not_lt.mpr (h w hw' (dual A hA w hpos))) hw

/-- Every common SDP on these objectives has a common family of PSD factors
and one nonnegative additive constant per objective. -/
theorem sdp_cert {n r : ℕ} {F : Word n → Word n → ℝ} {c : ℝ}
    (h : CommonSDP r F c) : SDPCert r (fun x b => c - F x b) := by
  obtain ⟨A,hA,H⟩ := Formulates.combine h (fun hu hv => hu.add hv) (fun ha hu => hu.smul ha)
  choose B η hB hη he using fun b => column A hA (fun x => c - F x b) (H b)
  exact ⟨A,B,η,hA,hB,hη,fun x b => he b x⟩

end Arbitrary.Fixed
