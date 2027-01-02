import Lifting.Analytic.SlackExtend
import Lifting.Balanced.SOSConverse

/-! The half-integral middle-layer functional on the cube. Its monomial moments
are realized by a tensor of the two coordinate dual functionals (evaluation at
zero and first difference). -/
noncomputable section
namespace OddMid
open Finset Balanced Balanced.Swap
open scoped BigOperators Classical

variable {n d : ℕ}

def bit (b : Bool) : ℝ := if b then 1 else 0
def mono (s : Mask n) (z : Word n) : ℝ := ∏ i ∈ s, bit (z i)
def dual (s : Mask n) (i : Fin n) (b : Bool) : ℝ :=
  if i ∈ s then (if b then 1 else -1) else (if b then 0 else 1)

def eval (f : Word n → ℝ) : ℝ :=
  ∑ s : Mask n, mom n ((n:ℝ)/2) s.card * ∑ z, (∏ i, dual s i (z i)) * f z

lemma eval_add (f g : Word n → ℝ) :
    eval (fun z => f z + g z) = eval f + eval g := by
  simp only [eval,mul_add,sum_add_distrib]

lemma eval_sub (f g : Word n → ℝ) :
    eval (fun z => f z - g z) = eval f - eval g := by
  simp only [eval,mul_sub,sum_sub_distrib]

lemma eval_scale (a : ℝ) (f : Word n → ℝ) :
    eval (fun z => a * f z) = a * eval f := by
  simp only [eval,mul_left_comm a,mul_sum]

lemma eval_sum {I : Type} (s : Finset I) (f : I → Word n → ℝ) :
    eval (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, eval (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [eval]
  | @insert i s hi ih => simp only [sum_insert hi, eval_add, ih]

lemma mono_prod (s : Mask n) (z : Word n) :
    mono s z = ∏ i, if i ∈ s then bit (z i) else 1 := by
  simp [mono,prod_ite_mem]

lemma mono_mul (s t : Mask n) (z : Word n) : mono s z * mono t z = mono (s ∪ t) z := by
  simp only [mono_prod,← prod_mul_distrib]
  refine prod_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;> cases h : z i <;> simp [hi,hj,bit]

lemma dual_mono (s t : Mask n) :
    (∑ z : Word n, (∏ i, dual s i (z i)) * mono t z) = if s = t then 1 else 0 := by
  let g (i : Fin n) (b : Bool) := dual s i b * (if i ∈ t then bit b else 1)
  simp only [mono_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum g]
  by_cases h : s = t
  · subst t
    rw [ite_eq_left rfl]
    apply prod_eq_one
    intro i _
    by_cases h : i ∈ s <;> norm_num [Fintype.sum_bool,g,dual,bit,h]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ : ∃ i, ¬(i ∈ s ↔ i ∈ t) := by
    by_contra! e
    exact h (Finset.ext e)
  apply prod_eq_zero (mem_univ i)
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [hs,ht] at hi <;> norm_num [Fintype.sum_bool,g,dual,bit,hs,ht]

lemma eval_mono (s : Mask n) : eval (mono s) = mom n ((n:ℝ)/2) s.card := by
  simp [eval,dual_mono]

lemma eval_one : eval (n:=n) (fun _ => 1) = 1 := by
  simpa [show (mono (∅ : Mask n)) = (fun _ => 1) by funext; simp [mono],mom] using eval_mono (∅ : Mask n)

lemma eval_const (a : ℝ) : eval (n:=n) (fun _ => a) = a := by
  simpa [eval_one] using eval_scale (n:=n) a (fun _ => 1)

def signs (z : Word n) := ∑ i, sgn (z i)

lemma sign_as_bit (i : Fin n) (z : Word n) : sgn (z i) = 1 - 2 * mono {i} z := by
  cases h : z i <;> norm_num [sgn,mono,bit,h]

lemma eval_moment (s : Mask n) (hs : s.card < n) :
    eval (fun z => signs z * mono s z) = 0 := by
  have e (z : Word n) (i : Fin n) :
      sgn (z i) * mono s z = mono s z - 2 * mono (insert i s) z := by
    rw [sign_as_bit,sub_mul,one_mul,mul_assoc,mono_mul,singleton_union]
  simp only [signs,sum_mul,e]
  rw [eval_sum univ (fun i z => mono s z - 2 * mono (insert i s) z)]
  simp only [
    eval_sub,eval_scale,eval_mono,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mom_sum s hs]
  ring

lemma eval_square (hn : 2 ≤ n) : eval (fun z : Word n => (signs z)^2) = 0 := by
  have h : eval (signs (n:=n)) = 0 := by
    simpa [mono] using eval_moment (∅ : Mask n) (by simp; omega)
  have e (z : Word n) : signs z ^ 2 = ∑ i, (signs z - 2 * (signs z * mono {i} z)) := by
    rw [sq,show signs z * signs z = signs z * ∑ i, sgn (z i) from rfl,mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [sign_as_bit]; ring
  simp only [e, eval_sum univ (fun i z => signs z - 2 * (signs z * mono {i} z))]
  refine sum_eq_zero (fun i _ => ?_)
  rw [eval_sub,eval_scale,h,eval_moment _ (by simp; omega)]
  ring

end OddMid
