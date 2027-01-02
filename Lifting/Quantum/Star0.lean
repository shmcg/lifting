import Lifting.Quantum.Frame
import Lifting.FourBit.Gadget
/-! A symmetric star decomposition of the exact four-bit fiber. -/
noncomputable section
namespace Quantum
open scoped BigOperators
open Finset Balanced Matrix
abbrev O := Bool × Bool × Bool
abbrev Obs (n : ℕ) := Fin n → O
abbrev Input (n : ℕ) := Fin n → Fin 4
def code (a b : Bool) : Fin 4 := if a then (if b then 3 else 2) else if b then 1 else 0
def pick (w : O) (e : Bool) : Fin 4 :=
  if w.1 then code w.2.2 (w.2.2 ^^ w.2.1)
  else if w.2.1 then code e w.2.2 else code w.2.2 e
def p (w : O) (x : Fin 4) : ℝ :=
  ((if pick w true = x then 1 else 0)+(if pick w false = x then 1 else 0))/2
def flip (z : Bool) (w : O) : O := (!w.1,w.2.1,w.2.2 ^^ (!z))
@[instance_reducible] def star : SmoothLift.System where
  X := Fin 4
  Y := O
  fx := inferInstance
  fy := inferInstance
  dx := inferInstance
  dy := inferInstance
  nx := inferInstance
  ny := inferInstance
  prior := fun _ => 1/4
  output := fun _ => 1/8
  posterior := p
  pnn := by intros; norm_num
  onn := by intros; norm_num
  knn := by intros; unfold p; positivity
  ototal := by norm_num [O,Fintype.sum_prod_type,Fintype.sum_bool]
  ktotal := by intro y; simp [p,← Finset.sum_div,Finset.sum_add_distrib]
  marginal := by
    intro u
    norm_num [O,Fintype.sum_prod_type,Fintype.sum_bool,p,pick,code,Fin.sum_univ_four]
    ring
  ρ := Real.sqrt (3/4)
  pos := by positivity
  lt := by rw [Real.sqrt_lt' (by norm_num : (0:ℝ)<1)]; norm_num
  contraction := by
    intro u
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/4)]
    norm_num [O,Fintype.sum_prod_type,Fintype.sum_bool,p,pick,code,Fin.sum_univ_four]
    nlinarith only [sq_nonneg (u 0-u 1-u 2+u 3)]

variable {n : ℕ}
def turn (z : Word n) (w : Obs n) : Obs n := fun i => flip (z i) (w i)
lemma twice (z : Word n) (w : Obs n) : turn z (turn z w) = w := by
  funext i
  exact (show ∀ z w, flip z (flip z w) = w by decide) _ _
def act (t : Word n) (w : Obs n) : Obs n :=
  fun i => ((w i).1,(w i).2.1,(w i).2.2 ^^ t i)
lemma act_twice (t : Word n) (w : Obs n) : act t (act t w) = w := by
  funext i; simp [act]

lemma turn_avg (z : Word n) (f : Obs n → ℝ) :
    (𝔼 w, f (turn z w)) = 𝔼 w, f w :=
  Fintype.expect_equiv (Function.Involutive.toPerm _ (twice z)) _ _ fun _ => rfl

def dist (w : Obs n) (x : Input n) := ∏ i, p (w i) (x i)
lemma dist_nn (w : Obs n) (x : Input n) : 0 ≤ dist w x :=
  prod_nonneg fun i _ => star.knn (w i) (x i)
lemma dist_sum (w : Obs n) : ∑ x, dist w x = 1 := by
  unfold dist
  rw [← Fintype.prod_sum (fun i => p (w i))]
  exact prod_eq_one fun i _ => star.ktotal (w i)

end Quantum
