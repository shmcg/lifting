import Lifting.Analytic.SlackPairs

/-! Linear lower bound for the entrywise problem. The two-letter Fourier
coefficients of the column factors are independent even when all entries
are perturbed separately. The matrix space has dimension r². -/
noncomputable section
namespace CliquePSD
open Finset Balanced Balanced.Swap CliqueLP
open scoped BigOperators Classical

variable {n r : ℕ}

def xorRow (x : Word n) : Choice n := fun i => (x i,false)
def xorCut (y : Word n) : Cut n := fun i v => y i ^^ v.1

lemma xor_selected (x y : Word n) :
    selected (xorRow x) (xorCut y) = shift y x := rfl

lemma xor_approx {T : Choice n → Cut n → ℝ} (ht : Entrywise T) (ho : Odd n)
    (x y : Word n) : |4*T (xorRow x) (xorCut y) - quad (shift y x)| ≤ 1 := by
  obtain ⟨hl,hu⟩ := ht (xorRow x) (xorCut y)
  rw [H_eq ho,xor_selected] at hl hu
  unfold allowance at hu
  unfold quad OddMid.signs
  exact abs_le.mpr ⟨by linarith,by linarith [show 0 ≤ 1/(n:ℝ)^2 by positivity]⟩

def vectors (B : Word n → Mat (Fin r)) (s : Pairs2 n) (p : Fin r × Fin r) :=
  fourier (fun y => B y p.1 p.2) s.val

lemma kill (B : Word n → Mat (Fin r)) (a : Pairs2 n → ℝ)
    (ha : ∑ s, a s • vectors B s = 0) (i j : Fin r) :
    (𝔼 y, B y i j * series a y) = 0 := by
  have h := congrFun ha (i,j)
  rw [Finset.sum_apply] at h
  simp only [Pi.smul_apply,Pi.zero_apply,smul_eq_mul,vectors,fourier] at h
  simp only [series,mul_sum,expect_sum_comm,mul_left_comm (B _ i j) (a _),← mul_expect]
  exact h

lemma rank_dim (A B : Word n → Mat (Fin r))
    (ht : ∀ x y, |4 * (A x * B y).trace - quad (shift y x)| ≤ 1) :
    n.choose 2 ≤ r*r := by
  have hv : LinearIndependent ℝ (vectors B) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    apply independent a _ ht
    intro x
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,mul_sum,sum_mul,
      mul_assoc,expect_sum_comm,← mul_expect,kill B a ha,mul_zero,sum_const_zero]
  have h := hv.fintype_card_le_finrank
  rw [pair_card,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin] at h
  exact h

theorem entry_lower (ho : Odd n) (hn : 3 ≤ n) (hr : ApproxOrder n r) :
    n ≤ 2*r := by
  obtain ⟨T,ht,A,B,_,_,hab⟩ := hr
  have h := rank_dim (fun x => A (xorRow x)) (fun y => B (xorCut y)) (by
    intro x y; rw [hab]; exact xor_approx ht ho x y)
  rw [Nat.choose_two_right] at h
  have h' : n*(n-1) ≤ 2*(r*r)+1 := by omega
  by_contra! e
  have hsmall : r+r ≤ n-1 := by omega
  have hmed := Nat.mul_le_mul e.le hsmall
  have hr1 : r ≥ 1 := by
    by_contra! hr0
    have hlim := Nat.mul_le_mul hn (show 2 ≤ n-1 by omega)
    rw [show r = 0 by omega] at h'
    omega
  nlinarith

end CliquePSD
