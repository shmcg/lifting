module
public import Lifting.Cycle.Scheme
public import Lifting.Cycle.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The six-line distribution on a cycle

Rows 0, 1, 2 are the edge's first, exceptional and second rows. Column
levels 0, 1, 2 denote the singleton, the level-two pair and the level-four
pair. We work with unnormalized marginal masses. Multiplying all
one-coordinate amounts by ℓ¹¹ avoids divisions in both marginal laws.
-/
@[expose] public section
noncomputable section
namespace AlgebraicCycle.Six
open Finset

theorem root : ∃ l : ℝ, 1 < l ∧ l ^ 15 = l ^ 3 + 1 := by
  let f : ℝ → ℝ := fun x => x^15 - (x^3+1)
  obtain ⟨x, hx, h⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num)
    (show ContinuousOn f _ by unfold f; fun_prop)
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f 2) by norm_num [f])
  change x^15 - (x^3+1) = 0 at h
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, sub_eq_zero.mp h⟩
  rintro rfl
  norm_num at h

abbrev Sample (I : Type*) := I × Fin 6
abbrev RowLabel (I : Type*) := I × Bool
abbrev ColLabel (I : Type*) := I × Fin 3

variable {I : Type*}

def wt (l : ℝ) (s : Sample I) : ℝ := ![l^11, l^8, l^3, l^6, l^5, 1] s.2
def μ (l : ℝ) (a : RowLabel I) (i : Fin 3) : ℝ :=
  if a.2 then ![l^6, l^5, 1] i else ![l^11, l^8, l^3] i
def ν (l : ℝ) (b : ColLabel I) (i : Bool) : ℝ :=
  if i then ![0, l^8, l^15] b.2 else ![l^5, l^6, l^11] b.2

def usesNext (r : Fin 6) : Bool := decide (r = 2 ∨ r = 5)
def row (s : Sample I) : RowLabel I := (s.1, decide (3 ≤ s.2))
def col (p : Equiv.Perm I) (s : Sample I) : ColLabel I :=
  (if usesNext s.2 then p s.1 else s.1, ![2,1,2,1,0,2] s.2)
def rt (s : Sample I) : Fin 3 := ![0,1,2,0,1,2] s.2
def ct (s : Sample I) : Bool := ![false,true,true,false,false,true] s.2

theorem wt_pos {l : ℝ} (hl : 1 < l) (s : Sample I) : 0 < wt l s := by
  have : 0 < l := by linarith
  rcases s with ⟨a,r⟩
  fin_cases r <;> simp [wt] <;> positivity

theorem row_law [Fintype I] [DecidableEq I] (l : ℝ) (a : RowLabel I) (i : Fin 3) :
    (∑ s : Sample I, if (row s,rt s) = (a,i) then wt l s else 0) = μ l a i := by
  rcases a with ⟨x,b⟩
  cases b <;> fin_cases i <;>
    simp +decide [Fintype.sum_prod_type, Fin.sum_univ_six, row, rt, wt, μ]

theorem col_law [Fintype I] [DecidableEq I] {l : ℝ} (he : l^15 = l^3+1)
    (p : Equiv.Perm I) (b : ColLabel I) (i : Bool) :
    (∑ s : Sample I, if (col p s,ct s) = (b,i) then wt l s else 0) = ν l b i := by
  rcases b with ⟨x,d⟩
  fin_cases d <;> cases i <;>
    simp +decide [Fintype.sum_prod_type, Fin.sum_univ_six, col, usesNext, ct, wt, ν,
      sum_add_distrib, ← Equiv.eq_symm_apply, he]

/-- Slot zero is the target. Slots one and two carry the two terms in the
expansion for h and mH. Slots three and four allow multiplication by 1−m
in the expansion for tH. Unused slots still select heavier indices. -/
def ri (s : Sample I) (k : Fin 5) : Fin 3 :=
  if k = 0 then rt s
  else if rt s = 0 then (if k = 2 then 0 else 1)
  else if rt s = 2 ∧ 3 ≤ k then 1 else 0

def ci (s : Sample I) (k : Fin 5) : Bool :=
  if k = 0 then ct s
  else if rt s = 0 then true
  else if s.2 = 4 then false
  else decide (k = 2 ∨ k = 4)

theorem gain {l : ℝ} (hl : 1 < l) (p : Equiv.Perm I) (s : Sample I) (k : Fin 5) :
    (if k = 0 then 1 else l) * (μ l (row s) (ri s 0) * ν l (col p s) (ci s 0)) ≤
      μ l (row s) (ri s k) * ν l (col p s) (ci s k) := by
  rcases s with ⟨a,r⟩
  fin_cases r <;> fin_cases k <;>
    simp +decide [μ, ν, row, col, ri, ci, rt, ct] <;> ring_nf <;>
    first | exact le_rfl | exact pow_le_pow_right₀ hl.le (by decide)

end AlgebraicCycle.Six
