import Lifting.Strengthening.FixedFormulation

/-! Polar inequalities valid for every common affine formulation. -/
noncomputable section
namespace Arbitrary.Fixed
open Finset
open Balanced (Word)

variable {n p : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]

private lemma lin_combo (f : (Fin p → ℝ) →ᵃ[ℝ] E) (pt : Word n → (Fin p → ℝ))
    (w : Word n → ℝ) :
    f.linear (∑ x, w x • pt x) = (∑ x, w x • f (pt x)) - (∑ x, w x) • f 0 := by
  simp only [map_sum, map_smul, f.decomp', Pi.sub_apply, smul_sub, sum_sub_distrib, sum_smul]

private lemma normalized (f : (Fin p → ℝ) →ᵃ[ℝ] E) (pt : Word n → (Fin p → ℝ))
    (w : Word n → ℝ) (hw : 0 < ∑ x, w x) :
    f ((∑ x, w x)⁻¹ • ∑ x, w x • pt x) =
      (∑ x, w x)⁻¹ • ∑ x, w x • f (pt x) := by
  conv_lhs => rw [f.decomp, Pi.add_apply, map_smul, lin_combo, smul_sub, inv_smul_smul₀ hw.ne']
  exact sub_add_cancel _ _

private lemma ray (f : (Fin p → ℝ) →ᵃ[ℝ] E) (pt : Word n → (Fin p → ℝ))
    (w : Word n → ℝ) (hw : 0 = ∑ x, w x) (t : ℝ) (u : Word n) :
    f (t • (∑ x, w x • pt x) + pt u) = t • (∑ x, w x • f (pt x)) + f (pt u) := by
  rw [← vadd_eq_add, f.map_vadd, vadd_eq_add, map_smul, lin_combo, ← hw, zero_smul, sub_zero]

/-- Positive total mass gives a normalized feasible point. A zero-mass
combination gives a ray through any one assignment point. A positive
objective slope along that ray contradicts the common upper bound. -/
theorem Formulates.combine {K : E → Prop} {F : Word n → Word n → ℝ} {c : ℝ}
    (h : Formulates E K F c) (hadd : ∀ {u v}, K u → K v → K (u+v))
    (hscale : ∀ {a : ℝ} {u}, 0 ≤ a → K u → K (a • u)) :
    ∃ A : Word n → E, (∀ x, K (A x)) ∧
      ∀ (b : Word n) (w : Word n → ℝ), 0 ≤ ∑ x, w x →
        K (∑ x, w x • A x) → 0 ≤ ∑ x, w x * (c - F x b) := by
  obtain ⟨p,e,A,eqn,pt,L,hpt,hL,hbound⟩ := h
  refine ⟨fun x => A (pt x), fun x => (hpt x).2, ?_⟩
  intro b w hw hK
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  rcases hw.eq_or_lt with hz|hp
  · rw [← hz, zero_mul, zero_sub, neg_nonneg]
    by_contra! hpos
    let u : Word n := fun _ => false
    let t := (c - F u b + 1) / (∑ x, w x * F x b)
    have hu : F u b ≤ c := (hL u b).symm.trans_le (hbound _ (hpt u).1 (hpt u).2 b)
    have ht : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have hpt' := hbound (t • (∑ x, w x • pt x) + pt u)
      (by simp only [ray eqn pt w hz, fun x => (hpt x).1, smul_zero, sum_const_zero, add_zero])
      (by rw [ray A pt w hz]; exact hadd (hscale ht hK) (hpt u).2) b
    rw [ray (L b) pt w hz] at hpt'
    simp only [hL, smul_eq_mul, t, div_mul_cancel₀ _ hpos.ne'] at hpt'
    linarith
  · have hb := hbound ((∑ x, w x)⁻¹ • ∑ x, w x • pt x)
      (by simp only [normalized eqn pt w hp, fun x => (hpt x).1, smul_zero, sum_const_zero])
      (by rw [normalized A pt w hp]; exact hscale (inv_nonneg.mpr hp.le) hK) b
    rw [normalized (L b) pt w hp] at hb
    simp only [hL, smul_eq_mul] at hb
    exact sub_nonneg.mpr ((inv_mul_le_iff₀ hp).mp hb)

end Arbitrary.Fixed
