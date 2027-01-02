import Lifting.Analytic.SlackModel
import Lifting.Analytic.SlackBound
import Lifting.Balanced.SOSMain

/-! Recover the exact selector columns of the common shift. A perturbation of
only 1/(4n²) below the quarter-edge threshold leaves a negative middle-layer
value, even though independent errors of the same size allow small factors. -/
noncomputable section
namespace CliquePSD
open Finset Balanced Balanced.Swap CliqueLP Real
open scoped MatrixOrder BigOperators Classical

variable {n r d : ℕ} {C c : ℝ}

lemma four_recovery :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ Arbitrary.SOSRecovery G C c := by
  obtain ⟨C,c,hC,hc,h⟩ := (exists_sos_iff_rank four).mpr four_rank
  exact ⟨C,c,hC,hc,(Arbitrary.ofBalanced_sos_iff four C c).mpr h⟩

lemma shift_obstruction (hrec : Arbitrary.SOSRecovery G C c)
    (ho : Odd n) (hd : 2 ≤ d) (hn : 4*d ≤ n) (hr : ShiftOrder n r) :
    1/(n:ℝ)^2 ≤ C * exp (-c*d) * (r*(n:ℝ)^2) := by
  obtain ⟨A,B,hA,hB,hab⟩ := hr
  let A' (x : Choice n) := (4:ℝ) • A x
  let B' (y : Choice n) := B (gadgetCut y)
  have hA' (x) : (A' x).PosSemidef := (hA x).smul (by norm_num)
  have hB' (y) : (B' y).PosSemidef := hB _
  let f (z : Word n) := (OddMid.signs z)^2 - 1/(n:ℝ)^2
  have h (x y : Choice n) :
      (A' x * B' y).trace = f (selected x (gadgetCut y)) := by
    rw [show A' x = (4:ℝ) • A x from rfl, Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
    change 4 * (A x * B (gadgetCut y)).trace = _
    rw [hab,shift_eq ho]
    rfl
  have hle (x y : Choice n) : (A' x * B' y).trace ≤ (n:ℝ)^2 := by
    rw [h]
    exact (sub_le_self _ (by positivity : 0 ≤ 1/(n:ℝ)^2)).trans (sum_sq _)
  obtain ⟨q,hq,he⟩ := hrec (d:=d) A' B' hA' hB' hle (sq_nonneg _)
  have hp : Arbitrary.profile G (fun x y => (A' x * B' y).trace) = f := by
    funext z
    rw [Arbitrary.profile_eq_fiber]
    calc
      _ = 𝔼 _ ∈ Arbitrary.fiber G z, f z := by
        refine expect_congr rfl (fun t ht => ?_)
        have ht' : selected t.1 (gadgetCut t.2) = z := funext (mem_filter.mp ht).2
        rw [h,ht']
      _ = _ := expect_const (Arbitrary.fiber_nonempty G z) _
  rw [hp] at he
  exact (OddMid.gap hn hd hq _).trans he

lemma shift_log (hrec : Arbitrary.SOSRecovery G C c) (hC : 0 < C) (hc : 0 < c)
    (ho : Odd n) (hn : 8 ≤ n) (hr : ShiftOrder n r) :
    c/8*n ≤ log r + (log C + c - 4*log (c/32)) ∧ 0 < (r:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he := shift_obstruction hrec ho (d := n/4) (by omega) (by omega) hr
  have hr' : 0 < (r:ℝ) := by
    have hp : 0 < r := by
      by_contra! e
      rw [show r = 0 by omega,Nat.cast_zero,zero_mul,mul_zero] at he
      exact (not_le_of_gt (by positivity : 0 < 1/(n:ℝ)^2)) he
    exact_mod_cast hp
  refine ⟨?_,hr'⟩
  have hl := log_le_log (by positivity) he
  rw [log_div (by norm_num) (by positivity),log_one,log_mul (by positivity) (by positivity),
    log_mul hC.ne' (by positivity),log_mul hr'.ne' (by positivity),
    log_exp,log_pow] at hl
  have hlin := log_le_sub_one_of_pos (show 0 < c/32*n by positivity)
  rw [log_mul (by positivity) hn'.ne'] at hlin
  have hfloor : (n:ℝ) ≤ 4*((n/4:ℕ):ℝ) + 4 := by
    exact_mod_cast (show n ≤ 4*(n/4)+4 by omega)
  push_cast at hl
  linarith [mul_le_mul_of_nonneg_left hfloor hc.le]

/-- Every PSD factorization of the uniform shift has exponential order. -/
theorem shift_lower : ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ, ∀ n, N ≤ n → Odd n →
    ∀ r, ShiftOrder n r → exp (b*n) ≤ r := by
  obtain ⟨C,c,hC,hc,hrec⟩ := four_recovery
  let K := log C + c - 4*log (c/32)
  obtain ⟨N,hN⟩ := exists_nat_gt (K / (c/16))
  refine ⟨c/16,by positivity,max 8 N,?_⟩
  intro n hn ho r hr
  obtain ⟨hl,hr'⟩ := shift_log hrec hC hc ho (by omega) hr
  have h : K < (n:ℝ) * (c/16) := (div_lt_iff₀ (by positivity)).mp
    (hN.trans_le (by exact_mod_cast (show N ≤ n by omega)))
  rw [← exp_log hr', exp_le_exp]
  unfold K at h
  linarith

end CliquePSD
