module

public import Lifting.FourBit.SoS.Fiber
public import Lifting.FourBit.SoS.Smoothing

/-! # Four-bit PSD lifting from balanced recovery

Fourier inversion converts the residual bound to uniform error without any
loss in dimension or rank.
-/

@[expose] public section

noncomputable section
namespace SOSLift
open Matrix Finset Gadget

variable {n r d : ℕ} {C c : ℝ}

theorem of_balanced_sos {f : Word (Fin n) → ℝ} (h : Balanced.Swap.SOS d f) : SOS d f := by
  induction h with
  | zero => exact .zero
  | square hf => exact .square hf
  | add _ _ ha hb => exact .add ha hb
  | scale ha _ ih => exact .scale ha ih

theorem selector_recovery : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ Balanced.SOSRecovery selector C c :=
  (Balanced.exists_sos_iff_rank selector).mpr selector_rank

/-- Fourier ℓ₁ recovery with linear rank dependence, including rank zero. -/
theorem fiber_fourier (recov : Balanced.SOSRecovery selector C c)
    (A : Addr (Fin n) → Mat (Fin r)) (B : Col (Fin n) → Mat (Fin r)) {M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ x, (A x).PosSemidef) (hB : ∀ b, (B b).PosSemidef)
    (hm : ∀ x b, (A x * B b).trace ≤ M) :
    ∃ q, SOS d q ∧
      (∑ s, |Balanced.fourier (fun z => fiber (fun x b => (A x * B b).trace) z - q z) s|)
        ≤ C * r * Real.exp (-c*d) * M := by
  obtain ⟨q,hq,he⟩ := recov (d := d) A B hA hB hm hM
  rw [profile_eq_fiber] at he
  exact ⟨q, of_balanced_sos hq, he.trans_eq (by ring)⟩

theorem uniform_of_fourier (F : Word (Fin n) → ℝ) (z : Word (Fin n)) :
    |F z| ≤ ∑ s, |Balanced.fourier F s| := by
  rw [← Balanced.Swap.inversion F z]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  have hsign (b : Bool) : |Balanced.sgn b| = 1 := by cases b <;> simp [Balanced.sgn]
  simp only [abs_mul, Balanced.chi, abs_prod, hsign, prod_const_one, mul_one, le_refl]

theorem fiber_uniform (recov : Balanced.SOSRecovery selector C c)
    (A : Addr (Fin n) → Mat (Fin r)) (B : Col (Fin n) → Mat (Fin r)) {M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ x, (A x).PosSemidef) (hB : ∀ b, (B b).PosSemidef)
    (hm : ∀ x b, (A x * B b).trace ≤ M) :
    ∃ q, SOS d q ∧ ∀ z, |q z - fiber (fun x b => (A x * B b).trace) z| ≤
      C * r * Real.exp (-c*d) * M := by
  obtain ⟨q,hq,he⟩ := fiber_fourier (d := d) recov A B hM hA hB hm
  refine ⟨q,hq,fun z => ?_⟩
  rw [abs_sub_comm]
  exact (uniform_of_fourier _ z).trans he

theorem rank_from_recovery (recov : Balanced.SOSRecovery selector C c)
    {ξ δ M : ℝ} {f : Word (Fin n) → ℝ}
    (hξ : 0 ≤ ξ) (hM : 0 ≤ M) (hf : ∀ z, f z ≤ M)
    (hs : Separated d f δ) (hfac : ApproxPSD r f ξ) :
    (δ - ξ) * Real.exp (c*d) ≤ C * r * (M + ξ) := by
  obtain ⟨A,B,hA,hB,ha⟩ := hfac
  have hb (x b) : (A x * B b).trace ≤ M + ξ := by
    linarith [(abs_le.mp (ha x b)).2, hf (word x b)]
  obtain ⟨q,hq,he⟩ := fiber_uniform (d := d) recov A B (add_nonneg hM hξ) hA hB hb
  have gap := hs q hq _ fun z =>
    (abs_sub_le _ _ _).trans (add_le_add (he z) (fiber_close ha z))
  rw [neg_mul, Real.exp_neg, mul_right_comm _ _ (M + ξ), ← div_eq_mul_inv] at gap
  exact (le_div_iff₀ (Real.exp_pos _)).mp (sub_le_iff_le_add.mpr gap)

lemma rank_le_sq (r : ℕ) : (r : ℝ) ≤ (r : ℝ)^2 := by
  exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) r

/-- Original quadratic bound, retained for compatibility. -/
theorem fiber_G4 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n r d : ℕ)
      (A : Addr (Fin n) → Mat (Fin r)) (B : Col (Fin n) → Mat (Fin r)) (M : ℝ),
      0 ≤ M → (∀ x, (A x).PosSemidef) → (∀ b, (B b).PosSemidef) →
      (∀ x b, (A x * B b).trace ≤ M) →
      ∃ h, SOS d h ∧ ∀ z, |h z - fiber (fun x b => (A x * B b).trace) z| ≤
        C * (r:ℝ)^2 * Real.exp (-c*d) * M := by
  obtain ⟨C,c,hC,hc,h⟩ := selector_recovery
  refine ⟨c,C,hc,hC,?_⟩
  intro n r d A B M hM hA hB hm
  obtain ⟨q,hq,he⟩ := fiber_uniform (d := d) h A B hM hA hB hm
  refine ⟨q,hq,fun z => (he z).trans ?_⟩
  gcongr
  exact rank_le_sq r

/-- Original quadratic lifting inequality, retained for compatibility. -/
theorem lifting_G4 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n r d : ℕ) (f : Word (Fin n) → ℝ) (δ ξ M : ℝ),
        0 ≤ ξ → 0 ≤ M → (∀ z, f z ≤ M) → Separated d f δ → ApproxPSD r f ξ →
        (δ-ξ) * Real.exp (c*d) ≤ C * (r:ℝ)^2 * (M+ξ) := by
  obtain ⟨C,c,hC,hc,h⟩ := selector_recovery
  refine ⟨c,C,hc,hC,?_⟩
  intro n r d f δ ξ M hξ hM hf hs hfac
  exact (rank_from_recovery h hξ hM hf hs hfac).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rank_le_sq r) hC.le)
      (add_nonneg hM hξ))

end SOSLift
