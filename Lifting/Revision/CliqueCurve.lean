import Lifting.Revision.CliqueUniform
import Lifting.Analytic.SlackShift
import Lifting.Analytic.SlackLinear
import Lifting.Arbitrary.Low

/-! Full slack matrix, with an independent upward perturbation at each entry. -/
noncomputable section
namespace CliquePSD
open Finset Balanced Balanced.Swap CliqueLP Real
open scoped MatrixOrder BigOperators Classical

variable {n r d m : ℕ} {η C c : ℝ}

def NearOrder (n : ℕ) (η : ℝ) (r : ℕ) : Prop :=
  ∃ T : Choice n → Cut n → ℝ,
    (∀ x y, H x y ≤ T x y ∧ T x y ≤ H x y + (1-η)/4) ∧ Factors T r

def rankUp (n : ℕ) (η : ℝ) := sInf {r | NearOrder n η r}

theorem near_diagonal (n : ℕ) (hη : η ≤ 1) : NearOrder n η (4^n) :=
  ⟨H,fun _ _ => ⟨le_rfl,by linarith⟩,diagonal_upper H H_nonneg⟩

theorem rankUp_min (n : ℕ) (hη : η ≤ 1) : IsLeast {r | NearOrder n η r} (rankUp n η) :=
  ⟨Nat.sInf_mem ⟨_,near_diagonal n hη⟩,fun _ hr => Nat.sInf_le hr⟩

lemma near_linear (ho : Odd n) (hn : 3 ≤ n) (hη : 0 ≤ η) (hr : NearOrder n η r) :
    n ≤ 2*r := by
  obtain ⟨T,ht,A,B,_,_,hab⟩ := hr
  have h := rank_dim (fun x => A (xorRow x)) (fun y => B (xorCut y)) (by
    intro x y
    rw [hab]
    obtain ⟨hl,hu⟩ := ht (xorRow x) (xorCut y)
    rw [H_eq ho,xor_selected] at hl hu
    unfold quad OddMid.signs
    exact abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [Nat.choose_two_right] at h
  have h' : n*(n-1) ≤ 2*(r*r)+1 := by omega
  by_contra! e
  have hmed := Nat.mul_le_mul e.le (show r+r ≤ n-1 by omega)
  have hr1 : r ≥ 1 := by
    by_contra! hr0
    have hlim := Nat.mul_le_mul hn (show 2 ≤ n-1 by omega)
    rw [show r = 0 by omega] at h'
    omega
  nlinarith

theorem near_small (ho : Odd n) (hn : 1 ≤ n) (hη : η ≤ 1/(n:ℝ)^2) :
    NearOrder n η (3*n+1) := by
  obtain ⟨T,ht,hT⟩ := entry_upper ho hn
  refine ⟨T,fun x y => ⟨(ht x y).1,?_⟩,hT⟩
  have h := (ht x y).2
  unfold allowance at h
  linarith

lemma near_obstruction (hrec : Arbitrary.SOSRecovery G C c) (ho : Odd n)
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hn : 20*m*d+1 ≤ n)
    (hη : 2/(m:ℝ)^2 ≤ η) (hr : NearOrder n η r) :
    η/2 ≤ C * exp (-c*d) * (r*(n:ℝ)^2) := by
  obtain ⟨T,ht,A,B,hA,hB,hab⟩ := hr
  let A' (x : Choice n) := (4:ℝ) • A x
  let B' (y : Choice n) := B (gadgetCut y)
  have hA' (x) : (A' x).PosSemidef := (hA x).smul (by norm_num)
  have hB' (y) : (B' y).PosSemidef := hB _
  let U (x y : Choice n) := (A' x * B' y).trace
  have h (x y : Choice n) : quad (selected x (gadgetCut y)) ≤ U x y ∧
      U x y ≤ quad (selected x (gadgetCut y)) + (1-η) := by
    have e : U x y = 4 * T x (gadgetCut y) := by
      unfold U A' B'
      rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,hab]
    obtain ⟨hl,hu⟩ := ht x (gadgetCut y)
    rw [H_eq ho] at hl hu
    unfold quad OddMid.signs
    constructor <;> linarith
  have hle (x y : Choice n) : U x y ≤ (n:ℝ)^2 := by
    have h0 := (h x y).2
    unfold quad OddMid.signs at h0
    linarith [sum_sq (selected x (gadgetCut y)),show 0 ≤ 2/(m:ℝ)^2 by positivity]
  obtain ⟨q,hq,he⟩ := hrec (d:=d) A' B' hA' hB' hle (sq_nonneg _)
  have hp (z : Word n) : |quad z - Arbitrary.profile G U z| ≤ 1-η := by
    rw [Arbitrary.profile_eq_fiber]
    conv_lhs => arg 1; lhs; rw [← expect_const (Arbitrary.fiber_nonempty G z) (quad z)]
    rw [← expect_sub_distrib]
    refine (abs_expect_le _ _).trans (expect_le (Arbitrary.fiber_nonempty G z) fun t ht => ?_)
    have ht' : selected t.1 (gadgetCut t.2) = z := funext (mem_filter.mp ht).2
    obtain ⟨hl,hu⟩ := h t.1 t.2
    rw [ht'] at hl hu
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  let E := C * exp (-c*d) * (r*(n:ℝ)^2)
  have hgap := OddMid.uniform_gap ho hm hd hn hq (M:=1-η+E) (fun z => by
    have hq' : |Arbitrary.profile G U z - q z| ≤ E :=
      (Arbitrary.abs_le_fourier (fun z => Arbitrary.profile G U z - q z) z).trans he
    exact (abs_sub_le (quad z) (Arbitrary.profile G U z) (q z)).trans (add_le_add (hp z) hq'))
  change η/2 ≤ E
  by_contra! h'
  have hs : 1-η+E ≤ 1 := by linarith [show 0 ≤ 2/(m:ℝ)^2 by positivity]
  have hb := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 1/(m:ℝ)^2)
  rw [show (2:ℝ)/(m:ℝ)^2 = 2*(1/(m:ℝ)^2) by ring] at hη
  linarith only [hb,hgap,hη,h']

end CliquePSD
