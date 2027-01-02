import Lifting.Strengthening.CliqueCut
import Lifting.Strengthening.CliqueLower
import Lifting.Arbitrary.SOS

/-! The full matrix has one row for each choice of the n clique vertices,
one column for every cut of all 4n vertices, and slack at the integral optimum.
No selector restriction is made in these definitions or the upper bounds. -/
noncomputable section
namespace CliquePSD
open Finset Balanced Balanced.Swap CliqueLP
open scoped MatrixOrder BigOperators Classical

variable {n r : ℕ}

def H (x : Choice n) (y : Cut n) := cap n 0 - value x y

def allowance (n : ℕ) := (1 - 1/(n:ℝ)^2)/4

def shifted (x : Choice n) (y : Cut n) := H x y + allowance n

def Entrywise (T : Choice n → Cut n → ℝ) : Prop :=
  ∀ x y, H x y ≤ T x y ∧ T x y ≤ H x y + allowance n

/-- A real PSD factorization of order r. -/
def Factors (T : Choice n → Cut n → ℝ) (r : ℕ) : Prop :=
  ∃ A : Choice n → Mat (Fin r), ∃ B : Cut n → Mat (Fin r),
    (∀ x, (A x).PosSemidef) ∧ (∀ y, (B y).PosSemidef) ∧
    ∀ x y, (A x * B y).trace = T x y

def ApproxOrder (n r : ℕ) := ∃ T : Choice n → Cut n → ℝ, Entrywise T ∧ Factors T r

def ShiftOrder (n r : ℕ) := Factors (shifted (n:=n)) r

lemma H_eq (ho : Odd n) (x : Choice n) (y : Cut n) :
    H x y = ((∑ i, sgn (selected x y i))^2 - 1)/4 := by
  unfold H cap value
  rw [Nat.odd_iff.mp ho,Nat.cast_one]
  ring

lemma H_nonneg (x : Choice n) (y : Cut n) : 0 ≤ H x y := by
  have h := slack_nonneg (a:=0) le_rfl (selected x y)
  rw [slack_eq] at h
  unfold H
  linarith

lemma allowance_nonneg (hn : 1 ≤ n) : 0 ≤ allowance n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact div_nonneg (sub_nonneg.mpr (div_le_self (by norm_num) (one_le_pow₀ h))) (by norm_num)

lemma shift_eq (ho : Odd n) (x : Choice n) (y : Cut n) :
    4 * shifted x y = (∑ i, sgn (selected x y i))^2 - 1/(n:ℝ)^2 := by
  rw [shifted,H_eq ho,allowance]
  ring

lemma sum_sq (z : Word n) : (∑ i, sgn (z i))^2 ≤ (n:ℝ)^2 := by
  have h : |∑ i, sgn (z i)| ≤ (n:ℝ) := by
    have hh (i : Fin n) : |sgn (z i)| = 1 := by cases h : z i <;> simp [sgn]
    simpa [hh] using abs_sum_le_sum_abs (fun i => sgn (z i)) univ
  simpa using pow_le_pow_left₀ (abs_nonneg _) h 2

/-- Diagonal factorization indexed by the clique instances. -/
theorem diagonal_upper (T : Choice n → Cut n → ℝ) (h : ∀ x y, 0 ≤ T x y) :
    Factors T (4^n) := by
  let e : Choice n ≃ Fin (4^n) := Fintype.equivFinOfCardEq (by simp [Choice, V])
  let a (x : Choice n) (i : Fin (4^n)) : ℝ := if i = e x then 1 else 0
  let b (y : Cut n) (i : Fin (4^n)) := T (e.symm i) y
  have ha (x) : 0 ≤ a x := fun i => by unfold a; split <;> norm_num
  have hb (y) : 0 ≤ b y := fun i => h _ _
  refine ⟨fun x => Matrix.diagonal (a x),fun y => Matrix.diagonal (b y),
    fun x => Matrix.PosSemidef.diagonal (ha x),
    fun y => Matrix.PosSemidef.diagonal (hb y),fun x y => ?_⟩
  rw [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  simp [a,b]

theorem shift_upper (hn : 1 ≤ n) : ShiftOrder n (4^n) :=
  diagonal_upper shifted fun x y => add_nonneg (H_nonneg x y) (allowance_nonneg hn)

lemma square_trace {I : Type} [Fintype I] (a b : I → ℝ) :
    (Matrix.vecMulVec a (star a) * Matrix.vecMulVec b (star b)).trace =
      (∑ i, a i * b i)^2 := by
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul,
    smul_eq_mul]
  simp only [dotProduct,star_trivial,sq]

abbrev Feature (n : ℕ) := Option (Fin n × Fin 3)
def encode : V ≃ Option (Fin 3) := Fintype.equivOfCardEq (by simp [V])

def left (x : Choice n) : Feature n → ℝ
  | none => 1
  | some (i,j) => if encode (x i) = some j then 1 else 0

def right (y : Cut n) : Feature n → ℝ
  | none => ∑ i, sgn (y i (encode.symm none))
  | some (i,j) => sgn (y i (encode.symm (some j))) - sgn (y i (encode.symm none))

lemma features (x : Choice n) (y : Cut n) :
    (∑ i, left x i * right y i) = ∑ i, sgn (selected x y i) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [left,right,one_mul,← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  cases he : encode (x i) with
  | none =>
    have h : x i = encode.symm none := by rw [← he,Equiv.symm_apply_apply]
    simp [selected,h]
  | some j =>
    have h : x i = encode.symm (some j) := by rw [← he,Equiv.symm_apply_apply]
    simp [selected,h]

/-- Independent errors are one-sided. Squaring the rank-(3n+1)
representation of the signed sum realizes the required approximation. -/
theorem entry_upper (ho : Odd n) (hn : 1 ≤ n) : ApproxOrder n (3*n+1) := by
  let e : Fin (3*n+1) ≃ Feature n := (Fintype.equivFinOfCardEq
    (show Fintype.card (Feature n) = 3*n+1 by simp [Feature,Nat.mul_comm])).symm
  let a (x : Choice n) (i) := Real.sqrt (allowance n) * left x (e i)
  let b (y : Cut n) (i) := right y (e i)
  refine ⟨fun x y => allowance n * (∑ i, sgn (selected x y i))^2, ?_,
    fun x => Matrix.vecMulVec (a x) (star (a x)),
    fun y => Matrix.vecMulVec (b y) (star (b y)),
    fun _ => Matrix.posSemidef_vecMulVec_self_star _,
    fun _ => Matrix.posSemidef_vecMulVec_self_star _,fun x y => ?_⟩
  · intro x y
    have hu := sum_sq (selected x y)
    have hl := H_nonneg x y
    rw [H_eq ho] at hl ⊢
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    unfold allowance
    constructor <;> field_simp <;> nlinarith
  · rw [square_trace]
    simp only [a,b,mul_assoc,← mul_sum,mul_pow,Real.sq_sqrt (allowance_nonneg hn)]
    rw [Equiv.sum_comp e (fun j => left x j * right y j),features]
end CliquePSD
