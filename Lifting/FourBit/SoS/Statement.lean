module

public import Lifting.FourBit.SoS.Main
public import Lifting.FourBit.SoS.Walsh
public import Lifting.FourBit.SoS.Dual

/-! # The recovery and rank inequalities in terms of the uniform distance and minimum rank -/

@[expose] public section

noncomputable section
namespace SOSLift
open Matrix Gadget
variable {n : ℕ} {X Y : Type}

/-- Uniform distance to sums of squares with root degree strictly less than d.
On finite function spaces the pi norm is the maximum of the absolute values. -/
def Δ (d : ℕ) (f : Word (Fin n) → ℝ) : ℝ :=
  sInf {ε : ℝ | ∃ g, SOS d g ∧ ‖g - f‖ = ε}

theorem distance_separated (d : ℕ) (f : Word (Fin n) → ℝ) : Separated d f (Δ d f) := by
  intro g hg ε he
  have hε : 0 ≤ ε := (abs_nonneg _).trans (he (fun _ => false))
  refine le_trans (b := ‖g - f‖) (csInf_le ?_ ⟨g,hg,rfl⟩) ?_
  · refine ⟨0,?_⟩
    rintro _ ⟨h,_,rfl⟩
    exact norm_nonneg _
  · apply (pi_norm_le_iff_of_nonneg hε).mpr
    intro z
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using he z

theorem distance_le_norm (d : ℕ) (f : Word (Fin n) → ℝ) : Δ d f ≤ ‖f‖ := by
  apply distance_separated d f _ SOS.zero
  intro z
  simpa only [zero_sub, abs_neg, Real.norm_eq_abs] using norm_le_pi_norm f z

/-- Real PSD factors of size r with entrywise additive error at most ξ. -/
def factors (r : ℕ) (M : X → Y → ℝ) (ξ : ℝ) : Prop :=
  ∃ (A : X → Mat (Fin r)) (B : Y → Mat (Fin r)),
    (∀ x, (A x).PosSemidef) ∧ (∀ b, (B b).PosSemidef) ∧
    ∀ x b, |(A x * B b).trace - M x b| ≤ ξ

/-- Used for nonnegative matrices at nonnegative error. Zero-dimensional factors are allowed. -/
def psdRank (M : X → Y → ℝ) (ξ : ℝ) : ℕ := sInf {r : ℕ | factors r M ξ}

theorem rank_attained [Fintype X] {M : X → Y → ℝ} {ξ : ℝ}
    (hM : ∀ x b, 0 ≤ M x b) (hξ : 0 ≤ ξ) : factors (psdRank M ξ) M ξ := by
  classical
  apply Nat.sInf_mem (s := {r : ℕ | factors r M ξ})
  let e := Fintype.equivFin X
  let A := fun x => diagonal (fun i => if i = e x then (1:ℝ) else 0)
  let B := fun b => diagonal (fun i => M (e.symm i) b)
  refine ⟨Fintype.card X,A,B,?_,?_,?_⟩
  · intro x
    apply PosSemidef.diagonal
    intro i
    change 0 ≤ if i = e x then (1:ℝ) else 0
    split <;> norm_num
  · exact fun b => PosSemidef.diagonal (fun i => hM _ _)
  · intro x b
    simpa [A,B,diagonal_mul_diagonal,trace_diagonal] using hξ

def liftG4 (f : Word (Fin n) → ℝ) (x : Addr (Fin n)) (b : Col (Fin n)) : ℝ :=
  f (word x b)


/-- Both conclusions of the PSD recovery theorem for the four-bit gadget,
with a common pair of positive constants. -/
theorem recovery_and_lifting_G4 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ (n d : ℕ) (M : Addr (Fin n) → Col (Fin n) → ℝ), (∀ x b, 0 ≤ M x b) →
      Δ d (fiber M) ≤ C * (psdRank M 0 : ℝ)^2 * Real.exp (-c*d) * ‖M‖) ∧
    (∀ (n d : ℕ) (f : Word (Fin n) → ℝ) (ξ : ℝ), (∀ z, 0 ≤ f z) →
      0 ≤ ξ → ξ < Δ d f →
      Real.sqrt ((Δ d f - ξ) / (C * (‖f‖ + ξ))) * Real.exp (c*d/2) ≤
        (psdRank (liftG4 f) ξ : ℝ)) := by
  obtain ⟨c,C,hc,hC,h⟩ := smoothing_G4
  refine ⟨c,C,hc,hC,?_,?_⟩
  · intro n d M hM
    obtain ⟨A,B,hA,hB,he⟩ := rank_attained hM (le_refl (0:ℝ))
    have heq (x b) : (A x * B b).trace = M x b :=
      sub_eq_zero.mp (abs_nonpos_iff.mp (he x b))
    have hb (x b) : (A x * B b).trace ≤ ‖M‖ := by
      rw [heq]
      exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
        ((norm_le_pi_norm (M x) b).trans (norm_le_pi_norm M x)))
    obtain ⟨g,hg,hg'⟩ := fiber_bound A B (norm_nonneg M) hA hB hb (h n _ d)
    simp_rw [heq] at hg'
    exact distance_separated d (fiber M) g hg _ hg'
  · intro n d f ξ hf hξ hsep
    have hp : 0 < C * (‖f‖ + ξ) := by
      have := hsep.trans_le (distance_le_norm d f)
      exact mul_pos hC (by linarith)
    have hf' (z) : f z ≤ ‖f‖ :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (norm_le_pi_norm f z))
    have hfac : ApproxPSD (psdRank (liftG4 f) ξ) f ξ :=
      rank_attained (M := liftG4 f) (fun x b => hf _) hξ
    have key := rank_sqrt_from_smoothing hξ (norm_nonneg f) hp hf'
      (distance_separated d f) hfac (h n _ d)
    have he : Real.exp (c*d) = (Real.exp (c*d/2))^2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [he, mul_div_right_comm, Real.sqrt_mul (div_nonneg (sub_nonneg.mpr hsep.le) hp.le),
      Real.sqrt_sq (Real.exp_pos _).le] at key
    exact key

/-- A fixed uniform gap gives an exponential lower bound with a single copy of the
four-bit gadget per coordinate. There is no relation required between d and n. -/
theorem fixed_gap_G4 :
    ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧
      ∀ (n d : ℕ) (f : Word (Fin n) → ℝ) (ξ : ℝ), (∀ z, 0 ≤ f z) → (∀ z, f z ≤ 1) →
        0 ≤ ξ → η + ξ ≤ Δ d f →
        a * Real.exp (c * d) ≤ (psdRank (liftG4 f) ξ : ℝ) := by
  obtain ⟨c,C,hc,hC,_,hlift⟩ := recovery_and_lifting_G4
  refine ⟨c / 2, by positivity, fun η hη => ⟨Real.sqrt (η / (C * 2)), by positivity, ?_⟩⟩
  intro n d f ξ hf hb hξ hgap
  have hlt : ξ < Δ d f := (lt_add_of_pos_left ξ hη).trans_le hgap
  have hnorm : ‖f‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro z
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf z)] using hb z
  have hsmall := hlt.trans_le (distance_le_norm d f)
  refine le_trans ?_ (hlift n d f ξ hf hξ hlt)
  rw [div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply Real.sqrt_le_sqrt
  exact div_le_div₀ (sub_nonneg.mpr hlt.le) (le_sub_iff_add_le.mpr hgap)
    (mul_pos hC (by linarith)) (mul_le_mul_of_nonneg_left (by linarith) hC.le)

end SOSLift
