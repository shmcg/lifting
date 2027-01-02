module

public import Lifting.Balanced.Smooth.Corrected
public import Lifting.Balanced.Smooth.Start

@[expose] public section

noncomputable section
namespace SmoothLift
set_option linter.concreteInstances false
variable [sys : System]
open Matrix Switch Corrected
open scoped MatrixOrder
abbrev Mat (r : Type) := Matrix r r ℝ
namespace End
variable {n : ℕ} {r : Type}
variable [Fintype r] [DecidableEq r]

omit [Fintype r] in
lemma target_bound (b : ℝ) (hb : 0 < b)
    (A : (Fin n → sys.X) → Mat r) (hA : ∀ x, A x ≤ 1) :
    Kmat 0 b (input A) ≤ (1 : W n → Mat r) := by
  have h := Kmat_mono le_rfl hb.le hb (G := input A) (H := fun _ => 1)
    (fun _ => hA _)
  rw [Kmat_constant] at h
  exact h

/-- Penultimate-frame formulation at an arbitrary cutoff and target error.
A single frame V is required for all outputs of a given A. -/
def LastCut (n : ℕ) (r : Type) [Fintype r] [DecidableEq r] (a b L η δ : ℝ) : Prop :=
  ∀ A : (Fin n → sys.X) → Mat r, (∀ x, (A x).PosSemidef) → (∀ x, A x ≤ 1) →
    ∃ (J : Type) (_ : Fintype J) (V : W n → Matrix J r ℝ),
      gram V = Kmat 0 a (input A) + η • (1 : W n → Mat r) ∧
      gram (cut a b L V) ≤ Kmat 0 b (input A) + η • (1 : W n → Mat r) ∧
      (Kmat 0 b (input A) + η • (1 : W n → Mat r)) - gram (cut a b L V) ≤
        δ • (Kmat 0 b (input A) + η • (1 : W n → Mat r))

end End


def budget : ℝ := 20 * 2048 * Real.exp 10
omit sys in
lemma budget_lb : 2048 ≤ budget := by
  unfold budget
  linarith [Real.add_one_le_exp 10]

set_option maxHeartbeats 800000 in
theorem last_cut (m n : ℕ) (r : Type) [Fintype r] [DecidableEq r] :
    End.LastCut n r (time m m) (time m (m+1)) (Scales.P m budget (m+1))
      (Corrected.η m) (Scales.δ (m+1)) := by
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
      Kmat 0 (time m i) (input A) + Corrected.η m • (1 : W n → Mat r) := by
    unfold U S P
    rw [tower_Kmat _ _ _ (by norm_num), tower_Kmat _ _ _ (by norm_num)]
  rw [ht] at hV hhi hlo
  exact ⟨L,l,V,hV,hhi,hlo⟩

end SmoothLift
