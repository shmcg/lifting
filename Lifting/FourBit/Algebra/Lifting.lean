module

public import Lifting.FourBit.Algebra.AlgebraRank

/-! # Tiling rank and communication for the four-bit selector -/

@[expose] public section
noncomputable section
namespace FourBit.Algebra
open Finset AlgebraicCycle Cslib.Communication.Lifting

variable {N A J K : Type*} [Field K] [Fintype N] [Fintype A] [Fintype J]

/-- Reindex the local maps so that recovery applies to the physical table directly. -/
def selectorScheme (K : Type*) [Field K] {l : ℝ} (hl : 1 < l) (he : l^6 = l+1) :
    Scheme SOSLift.Gadget.bit K l Sample Bool Pair R Pair Pair R Bool :=
  { scheme K hl he with
    row := fun _ => rowCode.symm
    col := fun _ => colCode.symm
    identity := by
      intro s x y z
      rw [← gadgetAgreement, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact fourLines s x y z }

/-- Four-bit analogue of the Index tiling lower bound. The hypothesis is the
same absence of a low-degree multilinear partition of unity. Tiling matrices
may overlap, have arbitrary field entries and use repeated answer labels. -/
theorem rank_sum_ge_of_no_partition {l : ℝ} (hl : 1 < l) (he : l ^ 6 = l + 1)
    (R : Cube N → A → Prop) {d : ℕ}
    (h : ¬ ∃ e : A → Finset N → K, (∀ i S, d ≤ S.card → e i S = 0) ∧
      (∀ z i, ¬ R z i → evalMultilinear (e i) z = 0) ∧
      ∀ z, (∑ i, evalMultilinear (e i) z) = 1)
    (T : J → Matrix (N → Fin 4) (N → Fin 4) K) (label : J → A)
    (hv : ∀ j x y, T j x y ≠ 0 → R (fun n => SOSLift.Gadget.bit (x n) (y n)) (label j))
    (hs : ∑ j, T j = Matrix.of fun _ _ => (1 : K)) :
    (√l) ^ d ≤ ∑ j, ((T j).rank : ℝ) := by
  classical
  refine rank_sum (g := SOSLift.Gadget.bit) (hard_iff.mpr h) label T ?_ hv
    ((selectorScheme K hl he).weightedRank hl _ (fun _ => zero_le_one) T)
  intro x y
  simpa only [Matrix.sum_apply, Matrix.of_apply] using congrArg (fun B => B x y) hs

theorem base_pow {l : ℝ} (hl : 1 < l) (he : l^6 = l+1) : 2 < (√l)^11 := by
  have h0 : 0 < l := zero_lt_one.trans hl
  have hx : 4 < l^11 := by
    apply lt_of_mul_lt_mul_right _ h0.le
    rw [← pow_succ, show 11+1 = 6*2 by decide, pow_mul, he]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hl)]
  have hs : ((√l)^11)^2 = l^11 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt h0.le]
  nlinarith [pow_nonneg (Real.sqrt_nonneg l) 11]

/-- The selector gives one bit of deterministic communication per eleven
degrees for every field. -/
theorem four_bit_communication (K : Type*) [Field K] :
    CommBound SOSLift.Gadget.bit K (1/11) := by
  obtain ⟨l,hl,he⟩ := root
  have h : Weighted SOSLift.Gadget.bit K (√l) :=
    fun w hw M => (selectorScheme K hl he).weightedRank hl w (fun j => (hw j).le) M
  have hb : 1 < √l := by nlinarith [Real.sq_sqrt (zero_lt_one.trans hl).le, Real.sqrt_nonneg l]
  rw [show (1/11 : ℝ) = 1/((11:ℕ):ℝ) by norm_num]
  exact @TilingBound.communication (Fin 4) (Fin 4) K _ _ _ SOSLift.Gadget.bit (√l)
    (Weighted.tiling (g := SOSLift.Gadget.bit) (K := K) (b := √l) h) hb 11 (base_pow hl he)

end FourBit.Algebra
