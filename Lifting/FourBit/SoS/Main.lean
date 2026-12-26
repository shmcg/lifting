module

public import Lifting.FourBit.SoS.Fiber
public import Lifting.FourBit.SoS.End
public import Lifting.FourBit.SoS.CorrectedBase
public import Lifting.FourBit.SoS.Corrected
public import Lifting.FourBit.SoS.Start

/-! # Approximate sum-of-squares degree lifts to real PSD rank through G₄ -/

@[expose] public section

noncomputable section
namespace SOSLift
open Matrix Switch Corrected
open scoped MatrixOrder Matrix.Norms.L2Operator

def budget : ℝ := 20 * 2048 * Real.exp 10
lemma budget_lb : 2048 ≤ budget := by
  unfold budget
  linarith [Real.add_one_le_exp 10]

set_option maxHeartbeats 800000 in
theorem last_cut (m n : ℕ) (r : Type) [Fintype r] [DecidableEq r] :
    End.LastCut n r (time m m) (time m (m+1)) (Scales.P m budget (m+1))
      (floorError m) (Scales.δ (m+1)) := by
  intro A hA ha
  let P := Kmat 0 (1/4) (input A)
  have hp : 0 ≤ input A := fun x => (hA _).nonneg
  have hp' : 0 ≤ P := by
    have h := Kmat_mono (le_refl (0:ℝ)) (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) hp
    rw [show Kmat 0 (1/4) (0 : W n → Mat r) = 0 from Kmat_constant _ _ _] at h
    exact h
  have hu : P ≤ 1 := End.target_bound _ (by norm_num) A ha
  obtain ⟨J,j,F,hF,hrel,hfirst⟩ := Branch.start m budget le_rfl P hp' hu

  let S := Kmat (1/4) (1/2) P
  have hS : 0 ≤ S := by
    have h := Kmat_mono (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num : (1:ℝ)/4 ≤ 1/2) (by norm_num) hp'
    rw [show Kmat (1/4) (1/2) (0 : W n → Mat r) = 0 from Kmat_constant _ _ _] at h
    exact h
  obtain ⟨L,l,V,hV,hhi,hlo⟩ := Corrected.finish m budget_lb S hS F hF hrel hfirst
  have ht (i : ℕ) : U S m i =
      Kmat 0 (time m i) (input A) + floorError m • (1 : W n → Mat r) := by
    unfold U S P
    rw [tower_Kmat _ _ _ (by norm_num), tower_Kmat _ _ _ (by norm_num)]
    rfl
  rw [ht] at hV hhi hlo
  exact ⟨L,l,V,hV,hhi,hlo⟩

theorem dyadic_smooth (m n d r : ℕ) : Smooth (Fin n) (Fin r) d (err m d budget r) := by
  have t := End.cut_smooth (d:=d) (time_pos m m) (time_strict m m)
    (show time m (m+1) ≤ 1 by linarith [time_hi m])
    (η_pos m).le (Scales.delta_bounds (m+1)).1.le (last_cut m n (Fin r))
  rw [tiltRate_eq (last_length m), Fintype.card_fin] at t
  exact t

/-- Averaged matrix recovery estimate. All dimensions share the same constants. -/
theorem smoothing_G4 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n r d : ℕ,
      Smooth (Fin n) (Fin r) d (C*r*Real.exp (-c*d)) := by
  obtain ⟨c,C,hc,hC,h⟩ := choose_scale (B:=budget) (by linarith [budget_lb])
  refine ⟨c,C,hc,hC,?_⟩
  intro n r d
  cases r with
  | zero =>
    intro A hA ha
    refine ⟨0, fun _ _ => 0, fun _ j => Fin.elim0 j, ?_⟩
    have hz (X : Mat (Fin 0)) : ‖X‖ = 0 := by rw [Subsingleton.elim X 0, norm_zero]
    simp [hz]
  | succ r =>
    obtain ⟨m,hm⟩ := h d
    exact smooth_mono (dyadic_smooth m n d (r+1)) (hm _ (by simp))

/-- Uniform SOS approximation of the fiber average of an arbitrary matrix given by PSD factors. -/
theorem fiber_G4 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n r d : ℕ)
      (A : Addr (Fin n) → Mat (Fin r)) (B : Col (Fin n) → Mat (Fin r)) (M : ℝ),
      0 ≤ M → (∀ x, (A x).PosSemidef) → (∀ b, (B b).PosSemidef) →
      (∀ x b, (A x * B b).trace ≤ M) →
      ∃ h, SOS d h ∧ ∀ z, |h z - fiber (fun x b => (A x * B b).trace) z| ≤
        C * (r:ℝ)^2 * Real.exp (-c*d) * M := by
  obtain ⟨c,C,hc,hC,h⟩ := smoothing_G4
  exact ⟨c,C,hc,hC,fun n r d A B M hM hA hB hm => fiber_bound A B hM hA hB hm (h n r d)⟩

/-- Approximate SOS root degree lifts to entrywise approximate real PSD rank for G₄. -/
theorem lifting_G4 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n r d : ℕ) (f : Word (Fin n) → ℝ) (δ ξ M : ℝ),
        0 ≤ ξ → 0 ≤ M → (∀ z, f z ≤ M) → Separated d f δ → ApproxPSD r f ξ →
        (δ-ξ) * Real.exp (c*d) ≤ C * (r:ℝ)^2 * (M+ξ) := by
  obtain ⟨c,C,hc,hC,h⟩ := smoothing_G4
  exact ⟨c,C,hc,hC,fun n r d f δ ξ M hξ hM hf hs hfac =>
    rank_from_smoothing hξ hM hf hs hfac (h n r d)⟩

end SOSLift
