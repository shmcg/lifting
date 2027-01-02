module

public import Lifting.FourBit.SoS.Channel
public import Lifting.FourBit.SoS.Mean
public import Lifting.FourBit.SoS.Recovery

/-! # Recovering the original matrix smoothing statement

The PSD rank proof uses balanced recovery directly. This separate specialization
keeps the earlier operator norm estimate for matrices bounded by the identity.
-/

@[expose] public section

noncomputable section
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
open Matrix Finset
namespace SOSLift
open Gadget

variable {ι R : Type} [Fintype R]
variable [Fintype ι] [DecidableEq ι] [DecidableEq R]

def profile (A : Addr ι → Mat R) (b : Col ι) (z : Word ι) :=
  𝔼 e, A (sampleWord b z e)

/-- Matrix-square smoothing, at fixed dimension, degree and error.
Only degree after fixing the column word is needed. -/
def Smooth (ι R : Type) [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]
    (d : ℕ) (err : ℝ) : Prop :=
  ∀ A : Addr ι → Mat R, (∀ x, (A x).PosSemidef) → (∀ x, A x ≤ 1) →
    ∃ (k : ℕ) (H : Col ι → Word ι → Matrix (Fin k) R ℝ),
      (∀ b j i, DegreeLT d (fun z => H b z j i)) ∧
      (𝔼 p : Col ι × Word ι, ‖profile A p.1 p.2 - (H p.1 p.2)ᴴ * H p.1 p.2‖) ≤ err

/-- The channel estimate controls matrices of trace at most one. -/
private theorem smooth_trace {C c : ℝ} (hC : 0 < C)
    (h : @SmoothLift.Estimate channelSystem C c) (n r d : ℕ)
    (A : Addr (Fin n) → Mat (Fin r)) (hA : ∀ x, (A x).PosSemidef)
    (ht : ∀ x, (A x).trace ≤ 1) :
    ∃ (k : ℕ) (H : Col (Fin n) → Word (Fin n) → Matrix (Fin k) (Fin r) ℝ),
      (∀ b j i, DegreeLT d (fun z => H b z j i)) ∧
      (𝔼 p : Col (Fin n) × Word (Fin n), ‖profile A p.1 p.2 - (H p.1 p.2)ᴴ * H p.1 p.2‖)
        ≤ C * Real.exp (-c*d) := by
  obtain ⟨J,t,H,hH,he⟩ := h n r d A hA ht
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, fun b z => (H (fun i => (b i,z i))).submatrix e id, ?_, ?_⟩
  · intro b j i
    exact (hH (e j) i).comp (fun k v => (b k, v))
  · have eq (w : Fin n → Fin 4 × Bool) :
        ((H w).submatrix e id)ᴴ * (H w).submatrix e id = (H w)ᴴ * H w := by
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
      rfl
    simp only [eq]
    let F := fun w : Fin n → Fin 4 × Bool =>
      profile A (fun i => (w i).1) (fun i => (w i).2) - (H w)ᴴ * H w
    refine mean_op_le F (by positivity) ?_
    change (∑ w : Fin n → Fin 4 × Bool, (∏ _i : Fin n, (1/8:ℝ)) *
      Balanced.Swap.frobSq ((∑ x : Fin n → Fin 4,
        (∏ i, channelSystem.posterior (w i) (x i)) • A x) - (H w)ᴴ * H w)) ≤ _ at he
    simp_rw [channel_mean A] at he
    exact he

/-- Normalize by the dimension to recover the operator norm formulation. -/
theorem smoothing_G4 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n r d : ℕ,
      Smooth (Fin n) (Fin r) d (C*r*Real.exp (-c*d)) := by
  obtain ⟨C,c,hC,hc,h⟩ := @SmoothLift.smoothing channelSystem
  refine ⟨c,C,hc,hC,?_⟩
  intro n r d A hA ha
  by_cases hr : r = 0
  · subst r
    refine ⟨0, fun _ _ => 0, fun _ j => Fin.elim0 j, ?_⟩
    have hz (X : Mat (Fin 0)) : ‖X‖ = 0 := by rw [Subsingleton.elim X 0, norm_zero]
    simp [hz]
  have hp : 0 < (r:ℝ) := by positivity
  let B := fun x => (r:ℝ)⁻¹ • A x
  have ht (x) : (B x).trace ≤ 1 := by
    unfold B
    rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ hp, mul_one]
    simpa using Balanced.Swap.trace_mono (ha x)
  obtain ⟨k,H,hH,he⟩ := smooth_trace hC h n r d B
    (fun x => (hA x).smul (inv_nonneg.mpr hp.le)) ht
  refine ⟨k,fun b z => Real.sqrt r • H b z, fun b j i => .smul _ (hH b j i), ?_⟩
  have hscale (b z) : profile A b z = (r:ℝ) • profile B b z := by
    simp only [profile, smul_expect, B, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  simp only [hscale, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← sq, Real.sq_sqrt hp.le, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos hp, ← mul_expect]
  exact (mul_le_mul_of_nonneg_left he hp.le).trans_eq (by ring)

end SOSLift
