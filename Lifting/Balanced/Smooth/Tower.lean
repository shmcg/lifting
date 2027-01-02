module

public import Lifting.Balanced.Smooth.Switch

@[expose] public section

/-!
# Composition of the reverse transition kernels
The tag on the disjoint union of initial and observed symbols lets us
recover an address input on the initial time slice by any extension.
-/

noncomputable section
namespace SmoothLift.Switch
set_option linter.concreteInstances false
variable [sys : System]
open Matrix Finset FinalDegree

variable {n : ℕ} {m r : Type}

/-- On Y symbols we fill in the arbitrary initial symbol.
The transition to time 0 puts zero weight on all such symbols. -/
def addr : I → X
  | .inl x => x
  | .inr _ => Classical.choice sys.nx

def input (A : (Fin n → X) → Matrix m r ℝ) (w : W n) : Matrix m r ℝ :=
  A (fun i => addr (w i))

lemma tower_kernel (a b c : ℝ) (hb : 0 < b) (z x : I) :
    ∑ y, kernelAll (b/c) z y * kernelAll (a/b) y x = kernelAll (a/c) z x := by
  have h : K (b/c) (K (a/b) (fun i => if i=x then (1:ℝ) else 0)) z =
      K (a/c) (fun i => if i=x then (1:ℝ) else 0) z := by
    cases z with
    | inl z => rfl
    | inr z =>
      have keep (p : ℝ) (f : I → ℝ) : fx (K p f) = fx f := rfl
      simp only [K, keep, fy, Local.mean]
      have hcomp : b/c * (a/b) = a/c := by
        rw [div_mul_div_comm, mul_comm c b, mul_div_mul_left _ _ hb.ne']
      generalize Gadget.channel _ z = u
      linear_combination ((if Sum.inr z = x then (1:ℝ) else 0)-u) * hcomp
  simp_rw [← kernelAll_eval] at h
  simpa only [mul_ite, mul_one, mul_zero, sum_ite_eq', sum_ite_eq, mem_univ, ite_true] using h

/-- Tower property of the product chain, including transitions starting at time 0. -/
theorem tower_Kmat (a b c : ℝ) (hb : 0 < b) (F : W n → Matrix m r ℝ) :
    Kmat b c (Kmat a b F) = Kmat a c F := by
  funext z
  unfold Kmat
  simp only [Finset.smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_smul]
  have h := Fintype.prod_sum (fun i y => kernelAll (b/c) (z i) y * kernelAll (a/b) y (x i))
  simp only [tower_kernel a b c hb, Finset.prod_mul_distrib] at h
  rw [h]

lemma kernelAll_at_one (z x : I) :
    kernelAll 1 z x = if x=z then 1 else 0 := by
  cases z with
  | inl z => rfl
  | inr z => cases x <;> simp [kernelAll, kernel, eq_comm]

theorem Kmat_self (a : ℝ) (ha : 0 < a) (F : W n → Matrix m r ℝ) :
    Kmat a a F = F := by
  funext z
  simp only [Kmat, div_self ha.ne', kernelAll_at_one, Fintype.prod_ite_zero, prod_const_one,
    ite_smul, one_smul, zero_smul]
  conv_rhs => rw [← Fintype.sum_ite_eq' z F]
  apply sum_congr rfl
  intro x _
  simp [funext_iff]

end SmoothLift.Switch
