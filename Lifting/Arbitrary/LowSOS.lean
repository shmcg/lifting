import Lifting.Arbitrary.Low
import Lifting.Arbitrary.SOS

/-! The rank-one scalar PSD case already forces the rectangle test. -/
noncomputable section
open Finset Matrix
open scoped BigOperators MatrixOrder
namespace Arbitrary
open Balanced (Word fourier)
open Balanced.Swap (Mat SOS DegreeLT)
variable {X Y : Type} [Fintype X] [Fintype Y]

lemma deg_of_sos {n d : ℕ} {f : Word n → ℝ} (h : SOS d f) : DegreeLT (d+d) f := by
  induction h with
  | zero => exact .zero
  | square hf => simp only [sq]; exact hf.mul hf
  | add _ _ ih ig => exact .add ih ig
  | scale ha _ ih => exact .smul _ ih

/-- The table asks for an approximation at every positive cutoff. -/
def SOSTable (G : Gadget X Y) (C c : ℝ) : Prop :=
  ∀ {n r d : ℕ}, 1 ≤ d → ∀ (A : (Fin n → X) → Mat (Fin r)) (B : (Fin n → Y) → Mat (Fin r))
    {L : ℝ}, (∀ x, (A x).PosSemidef) → (∀ y, (B y).PosSemidef) →
    (∀ x y, (A x * B y).trace ≤ L) → 0 ≤ L →
    ∃ q, SOS d q ∧
      (∑ s, |fourier (fun z => profile G (fun x y => (A x * B y).trace) z - q z) s|) ≤
      C * Real.exp (-c * d) * (r * L)

lemma sosTable_of_sos {G : Gadget X Y} {C c : ℝ} (h : SOSRecovery G C c) : SOSTable G C c :=
  fun {_ _ _} _ => h

theorem low_of_sosTable {G : Gadget X Y} {C c : ℝ} (hc : 0 < c) (hrec : SOSTable G C c) :
    Low G := by
  obtain ⟨m,hm⟩ := exists_nat_gt (64*C/c)
  let d := m+1
  have hsmall : C * Real.exp (-c * (d : ℝ)) < 1/64 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    have h := (div_lt_iff₀ hc).mp hm
    have hd : (d : ℝ) = (m : ℝ)+1 := by simp [d]
    nlinarith [Real.add_one_le_exp (c * (d : ℝ))]
  refine ⟨d+d, ?_⟩
  intro n u v hu hv
  let M : ℝ → Mat (Fin 1) := fun a => a • 1
  have pos (a : ℝ) (h : a = 0 ∨ a = 1) : (M a).PosSemidef := by
    rcases h with rfl|rfl <;> simp [M, Matrix.PosSemidef.zero, Matrix.PosSemidef.one]
  have tr (a b : ℝ) : (M a * M b).trace = a*b := by
    simp [M, mul_comm]
  have hb (x y) : (M (u x) * M (v y)).trace ≤ 1 := by
    rw [tr]
    rcases hu x with h|h <;> rcases hv y with k|k <;> norm_num [h,k]
  obtain ⟨q,hq,herr⟩ := hrec (d := d) (Nat.succ_pos _) (fun x => M (u x)) (fun y => M (v y))
    (fun x => pos _ (hu x)) (fun y => pos _ (hv y)) hb zero_le_one
  simp only [tr, Nat.cast_one, mul_one] at herr
  refine ⟨q,deg_of_sos hq,?_⟩
  intro z
  exact (abs_le_fourier (fun z => profile G (fun x y => u x * v y) z - q z) z).trans
    (herr.trans hsmall.le)

theorem low_of_sos {G : Gadget X Y} {C c : ℝ} (hc : 0 < c) (h : SOSRecovery G C c) : Low G :=
  low_of_sosTable hc (sosTable_of_sos h)

end Arbitrary
