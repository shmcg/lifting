module

public import Lifting.FourBit.SoS.Rate

@[expose] public section

noncomputable section
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
open Matrix Finset
namespace SOSLift
open Gadget
variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] {d : ℕ}

def fiber (M : Addr ι → Col ι → ℝ) (z : Word ι) : ℝ :=
  𝔼 p : Col ι × Word ι, 𝔼 e, M (sampleWord p.1 z e) p.1

lemma fiber_eq (M : Addr ι → Col ι → ℝ) (z : Word ι) :
    fiber M z = 𝔼 b, (∑ x, if word x b = z then M x b else 0) / (2:ℝ)^Fintype.card ι := by
  have he (b : Col ι) : (∑ x, if word x b = z then M x b else 0) / (2:ℝ)^Fintype.card ι =
      𝔼 e, M (sampleWord b z e) b := by
    rw [sum_fiber (fun x => M x b), expect_eq_sum_div_card]
    simp
  simp_rw [he]
  rw [fiber, ← Finset.univ_product_univ, Finset.expect_product]
  simp

theorem fiber_from_smoothing (A : Addr ι → Mat R) (B : Col ι → Mat R)
    {err L : ℝ} (hL : 0 ≤ L) (hA : ∀ x, (A x).PosSemidef)
    (ha : ∀ x, A x ≤ 1) (hB : ∀ b, (B b).PosSemidef)
    (hb : ∀ b, (B b).trace ≤ L) (smooth : Smooth ι R d err) :
    ∃ h, SOS d h ∧ ∀ z,
      |h z - fiber (fun x b => (A x * B b).trace) z| ≤ err * L := by
  obtain ⟨k,H,hH,he⟩ := smooth A hA ha
  let G := fun (p : Col ι × Word ι) z => H (twist p.2 p.1) (shift p.2 z)
  let t := fun (p : Col ι × Word ι) z => ((G p z)ᴴ * G p z * B p.1).trace
  refine ⟨fun z => 𝔼 p, t p z, SOS.avg (f := t) ?_, ?_⟩
  · intro p
    refine gram_sos (G p) (fun j i => ?_) _ (hB p.1)
    exact (hH (twist p.2 p.1) j i).comp (fun a v => (p.2 a ^^ v))

  intro z
  let E := fun p : Col ι × Word ι => ‖profile A p.1 p.2 - (H p.1 p.2)ᴴ * H p.1 p.2‖
  rw [fiber, ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right he hL))
  change _ ≤ (𝔼 p, E p) * L
  rw [← Fintype.expect_equiv (randomize z) (fun p => E (randomize z p)) E
    (fun _ => rfl), Finset.expect_mul]
  apply Finset.expect_le_expect
  intro p _
  rw [← profile_trace, abs_sub_comm]
  change |(profile A p.1 z * B p.1).trace - ((G p z)ᴴ * G p z * B p.1).trace| ≤
    ‖profile A (twist p.2 p.1) (shift p.2 z) - (G p z)ᴴ * G p z‖ * L
  rw [profile_twist, ← Matrix.trace_sub, ← Matrix.sub_mul]
  exact (trace_bound _ _ (hB _)).trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))

theorem fiber_bound {r : ℕ} (A : Addr ι → Mat (Fin r)) (B : Col ι → Mat (Fin r))
    {M C c : ℝ} (hM : 0 ≤ M) (hA : ∀ x, (A x).PosSemidef) (hB : ∀ b, (B b).PosSemidef)
    (hm : ∀ x b, (A x * B b).trace ≤ M)
    (hs : Smooth ι (Fin r) d (C * r * Real.exp (-c * d))) :
    ∃ h, SOS d h ∧ ∀ z, |h z - fiber (fun x b => (A x * B b).trace) z| ≤
        C * (r:ℝ)^2 * Real.exp (-c*d) * M := by
  obtain ⟨D,F,hD,hF,hd,hf,ht⟩ := normalize_PSD A B hA hB hm
  obtain ⟨h,h₁,h₂⟩ := fiber_from_smoothing D F
    (by positivity : 0 ≤ (Fintype.card (Fin r):ℝ)*M) hD hd hF hf hs
  simp_rw [ht, Fintype.card_fin] at h₂
  exact ⟨h,h₁,fun z => (h₂ z).trans_eq (by ring)⟩

end SOSLift
