import Lifting.Arbitrary.LowSigned
import Lifting.Arbitrary.SignedMatrix

/-! Fourier approximation at every positive cutoff, with the ordinary real
rank of the input matrix. Rectangles already suffice for the converse. -/
noncomputable section
namespace Arbitrary
open scoped BigOperators
open Finset
open Balanced (fourier weightedMass)
open Balanced.Swap (DegreeLT)
open Balanced.Positive (cutFourier)

variable {X Y : Type} [Fintype X] [Fintype Y] {G : Gadget X Y}

def SignedTable (G : Gadget X Y) (C c : ℝ) : Prop :=
  ∀ {n d : ℕ}, 1 ≤ d → ∀ (M : Matrix (Fin n → X) (Fin n → Y) ℝ) (L : ℝ),
    0 ≤ L → (∀ x y, |M x y| ≤ L) →
    ∃ q, DegreeLT d q ∧
      (∑ s, |fourier (fun z => profile G M z - q z) s|) ≤
        C * Real.exp (-c * d) * (M.rank * L)

theorem signedTable_of_signed [Nonempty X] [Nonempty Y] {l : ℝ} (hl : 1 < l)
    (hs : SignedRecovery G l) : SignedTable G 1 (Real.log l) := by
  intro n d hd M L hL hM
  cases d with
  | zero => omega
  | succ d =>
    have hl' : 0 < l := by linarith
    have hr : √(M.rank : ℝ) ≤ M.rank := by
      rw [Real.sqrt_le_self_iff]
      exact_mod_cast (show M.rank = 0 ∨ 1 ≤ M.rank from by omega)
    have hm : √(𝔼 x, 𝔼 y, M x y ^ 2) ≤ L := by
      rw [Real.sqrt_le_left hL]
      refine expect_le univ_nonempty (fun x _ => expect_le univ_nonempty (fun y _ => ?_))
      exact sq_le_sq.mpr ((hM x y).trans (le_abs_self _))
    have hb : weightedMass l (profile G M) ≤ M.rank * L :=
      (Signed.matrix_bound hl'.le hs M).trans
        (mul_le_mul hr hm (Real.sqrt_nonneg _) (by positivity))
    refine ⟨cutFourier d (profile G M), cut_degree _ _, (cut_error hl d _).trans ?_⟩
    rw [one_mul, neg_mul, Real.exp_neg, mul_comm (Real.log l), Real.exp_natCast_mul,
      Real.exp_log hl', ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hb (by positivity)

theorem low_of_signedTable {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (H : SignedTable G C c) : Low G := by
  obtain ⟨m,hm⟩ := exists_nat_gt (64*C/c)
  let d := m+1
  have hsmall : C * Real.exp (-c * d) ≤ 1/64 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h := (div_lt_iff₀ hc).mp hm
    have hd : (d : ℝ) = (m : ℝ)+1 := by simp [d]
    nlinarith [Real.add_one_le_exp (c * d)]
  refine ⟨d, ?_⟩
  intro n u v hu hv
  let M := Matrix.vecMulVec u v
  have hr : (M.rank : ℝ) ≤ 1 := by exact_mod_cast Matrix.rank_vecMulVec_le u v
  have hb (x y) : |M x y| ≤ 1 := by
    change |u x * v y| ≤ 1
    rcases hu x with h|h <;> rcases hv y with k|k <;> norm_num [h,k]
  obtain ⟨q,hq,ha⟩ := H (d := d) (Nat.succ_pos _) M 1 zero_le_one hb
  refine ⟨q,hq,fun z => (abs_le_fourier (fun w => profile G M w - q w) z).trans
    (ha.trans ?_)⟩
  rw [mul_one]
  exact (mul_le_of_le_one_right (by positivity) hr).trans hsmall

end Arbitrary
