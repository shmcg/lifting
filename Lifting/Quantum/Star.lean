import Lifting.Quantum.Star0
noncomputable section
namespace Quantum
open Finset Balanced
open scoped BigOperators
variable {n : ℕ}
def g (x y : Input n) : Word n := fun i => SOSLift.Gadget.bit (x i) (y i)
set_option maxHeartbeats 1600000 in
lemma letter (x y : Fin 4) (z : Bool) :
    ∑ w : O, p w x * p (flip z w) y =
      if SOSLift.Gadget.bit x y = z then 1 else 0 := by
  fin_cases x <;> fin_cases y <;> cases z <;>
    norm_num [O,Fintype.sum_prod_type,Fintype.sum_bool,p,pick,code,flip,SOSLift.Gadget.bit]

lemma joint (x y : Input n) (z : Word n) :
    ∑ w : Obs n, dist w x * dist (turn z w) y = if g x y = z then 1 else 0 := by
  simp only [dist,turn,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i w => p w (x i) * p (flip (z i) w) (y i))]
  simp [letter,Fintype.prod_ite_zero,g,funext_iff]

def fiber (M : Input n → Input n → ℝ) (z : Word n) :=
  (∑ x, ∑ y, if g x y = z then M x y else 0) / (Fintype.card (Obs n) : ℝ)

lemma fiber_eq (M : Input n → Input n → ℝ) (z : Word n) :
    (𝔼 w, ∑ x, ∑ y, dist w x * dist (turn z w) y * M x y) = fiber M z := by
  rw [Fintype.expect_eq_sum_div_card, fiber,sum_comm]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [← Finset.sum_mul,joint,ite_mul,one_mul,zero_mul]

lemma fiber_swap (M : Input n → Input n → ℝ) (z : Word n) :
    fiber (fun x y => M y x) z = fiber M z := by
  have he (x y : Input n) : g x y = g y x := by
    funext i
    exact (show ∀ a b, SOSLift.Gadget.bit a b = SOSLift.Gadget.bit b a by decide) _ _
  unfold fiber
  rw [sum_comm]
  exact congrArg (· / (Fintype.card (Obs n) : ℝ)) (sum_congr rfl fun x _ =>
    sum_congr rfl fun y _ => by rw [he y x])
end Quantum
