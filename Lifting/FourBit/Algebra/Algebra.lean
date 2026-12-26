module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Lifting.FourBit.Algebra.Elimination
/-!
# Four-bit algebraic recovery

A row is two bits, a column is an address and a bit. A table entry says
whether the addressed bit agrees with the column's bit. All sign arithmetic
takes place in the field, including characteristic two. Prices are real.
-/

@[expose] public section
noncomputable section
open Finset
namespace FourBit.Algebra
abbrev Pair := Bool × Bool
abbrev R := Fin 4
abbrev Sample := Bool × R

def atBit (x : Pair) (a : Bool) := if a then x.2 else x.1
def G (x y : Pair) := decide (atBit x y.1 = y.2)
def col (s : Sample) : Pair := (if s.2 < 2 then s.1 else !s.1, s.2 == 1)
def target (s : Sample) : Bool := decide (2 ≤ s.2)

def μ (l : ℝ) (_ : Bool) (i : R) : ℝ := ![l^4, l^3, l, 1] i
def ν (l : ℝ) (b : Pair) (i : Bool) : ℝ :=
  if b.2 then (if i then 0 else l^3) else (if i then l^6 else l^4)
def wt (l : ℝ) (s : Sample) := μ l s.1 s.2

theorem root : ∃ l : ℝ, 1 < l ∧ l ^ 6 = l + 1 := by
  let f : ℝ → ℝ := fun x => x^6 - (x+1)
  obtain ⟨x, hx, h⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num)
    (show ContinuousOn f _ by unfold f; fun_prop)
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f 2) by norm_num [f])
  change x^6 - (x+1) = 0 at h
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, sub_eq_zero.mp h⟩
  rintro rfl
  norm_num at h

theorem wt_pos {l : ℝ} (hl : 1 < l) (s : Sample) : 0 < wt l s := by
  have : 0 < l := by linarith
  rcases s with ⟨a,i⟩
  fin_cases i <;> simp [wt, μ] <;> positivity

theorem row_law (l : ℝ) (a : Bool) (i : R) :
    (∑ s : Sample, if (s.1,s.2) = (a,i) then wt l s else 0) = μ l a i := by
  simp [wt]

theorem col_law {l : ℝ} (he : l^6 = l+1) (b : Pair) (i : Bool) :
    (∑ s : Sample, if (col s,target s) = (b,i) then wt l s else 0) = ν l b i := by
  rcases b with ⟨a,d⟩
  cases a <;> cases d <;> cases i <;>
    simp +decide [Fintype.sum_prod_type, Fin.sum_univ_four, wt, μ, ν,
      col, target, he]

variable {K : Type*} [Field K]
def bit (x : Bool) : K := if x then 1 else 0
def e (a : Bool) (i : R) (x : Pair) : K :=
  let m : K := bit (!atBit x a)
  let y : K := bit (!atBit x (!a))
  ![1,m,y,m*y] i

def h (b : Pair) (i : Bool) (y : Pair) : K :=
  if y.1 = b.1 then
    if b.2 then bit (i == y.2)
    else if y.2 then 1 else if i then -1 else 0
  else 0

def ed (a : Bool) (i : R) (x : Pair) : K :=
  let f := fun (m z : Bool) => if m then (if z then (-1:K) else 1) else bit z
  f (decide (i.val % 2 = 1)) (atBit x a) * f (decide (i.val ≥ 2)) (atBit x (!a))

def hd (b : Pair) (i : Bool) (y : Pair) : K :=
  if y.1 = b.1 then
    if b.2 then bit (i == y.2)
    else if i then -(bit (!y.2) : K) else 1
  else 0

theorem e_dual (a : Bool) (i j : R) :
    (∑ x, (ed a i x : K) * e a j x) = if i = j then 1 else 0 := by
  cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, ed, e, bit, atBit]

theorem h_dual (b : Pair) (i j : Bool) :
    (∑ x, (hd b i x : K) * h b j x) = if i = j then 1 else 0 := by
  rcases b with ⟨a,d⟩
  cases a <;> cases d <;> cases i <;> cases j <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, hd, h, bit]

/-- Terms 0 and 1 are constant in the output. Terms 2 and 3 have a
factor of z−1. Missing entries in the four-line table get coefficient zero. -/
def ri (r k : R) : R :=
  if k = 0 then r else if r = 0 then (if k = 2 then 0 else 1)
  else if r = 3 then 1 else 0

def ci (r k : R) : Bool :=
  if k = 0 then decide (2 ≤ r) else if r = 0 then true
  else if r = 1 then false else decide (k = 3)

def coef (r k : R) : K :=
  if k = 0 then 1 else if r = 0 then ![0,-1,1,-2] k
  else if r = 1 then ![0,0,1,0] k else ![0,-1,-2,1] k

def leftMask (s : Sample) (x : Pair) : K :=
  let m : K := e s.1 1 x
  let y : K := e s.1 2 x
  ![1, 2*m-1, 2*y-1, m*(2*y-1)] s.2

def rightMask (s : Sample) (y : Pair) : K :=
  if s.2 = 0 then bit (s.1 == y.1) else h (col s) (target s) y

def shift (k : R) (z : Bool) : K := if k < 2 then 1 else bit z - 1

set_option maxHeartbeats 8000000 in
theorem fourLines (s : Sample) (x y : Pair) (z : Bool) :
    (if G x y = z then (leftMask s x : K) * rightMask s y else 0) =
      ∑ k : R, coef s.2 k * shift k z *
        ((e s.1 (ri s.2 k) x : K) * h (col s) (ci s.2 k) y) := by
  rcases s with ⟨a,r⟩
  rcases x with ⟨p,q⟩
  rcases y with ⟨b,d⟩
  fin_cases r <;> cases a <;> cases b <;> cases d <;> cases p <;> cases q <;> cases z <;>
    simp +decide [Fin.sum_univ_four, leftMask, rightMask, ri, ci,
      h, e, coef, shift, bit] <;> ring

theorem gain {l : ℝ} (hl : 1 < l) (s : Sample) (k : R) :
    (if k = 0 then 1 else l) * (μ l s.1 s.2 * ν l (col s) (target s)) ≤
      μ l s.1 (ri s.2 k) * ν l (col s) (ci s.2 k) := by
  have h0 : 0 < l := by linarith
  rcases s with ⟨a,r⟩
  fin_cases r <;> fin_cases k <;>
    simp +decide [μ,ν,col,target,ri,ci] <;> ring_nf <;>
    first | exact le_rfl | exact pow_le_pow_right₀ hl.le (by decide)

end FourBit.Algebra
