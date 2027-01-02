module

public import Lifting.Balanced.Smooth.Switch

@[expose] public section

/-! # Gram conservation for the product switch channel -/

noncomputable section
namespace SmoothLift.Switch
set_option linter.concreteInstances false
variable [sys : System]
open Matrix Real Finset FinalDegree Tensor
open scoped MatrixOrder

variable {n : ℕ} {m r : Type} [Fintype m] [Fintype r]

lemma k_total (p : ℝ) (z : I) : ∑ i, kernelAll p z i = 1 := by
  cases z with
  | inl x => simp [kernelAll]
  | inr y => exact kernel_one _ _

lemma k_nn {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (z x : I) :
    0 ≤ kernelAll p z x := by
  have := sub_nonneg.mpr hp'
  cases z with
  | inl _ => simp only [kernelAll]; split <;> norm_num
  | inr y =>
    cases x with
    | inl x => exact mul_nonneg this (sys.knn y x)
    | inr x => simp only [kernelAll, kernel]; split <;> positivity

lemma weight_nn {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (z : I) (j : Option I) :
    0 ≤ weight p z j := by
  cases j with
  | none => exact zero_le_one
  | some _ => exact k_nn hp hp' _ _

lemma prob_nn {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (z : W n) (j : R n) : 0 ≤ prob a b z j :=
  Finset.prod_nonneg fun _ _ =>
    weight_nn (div_nonneg ha hb.le) ((div_le_one hb).mpr hab) _ _

def op (p : ℝ) (z : I) (j : Option I) (x : I) := √(weight p z j) * row p z j x

def opAll (a b : ℝ) (z : W n) (j : R n) (x : W n) := ∏ i, op (a/b) (z i) (j i) (x i)

lemma opAll_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (z : W n) (j : R n) (x : W n) :
    opAll a b z j x = √(prob a b z j) * coeff a b z j x := by
  unfold opAll op prob coeff
  rw [Finset.prod_mul_distrib]
  congr 1
  have h : (∏ i, √(weight (a/b) (z i) (j i)))^2 = ∏ i, weight (a/b) (z i) (j i) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => Real.sq_sqrt (weight_nn (div_nonneg ha hb.le) ((div_le_one hb).mpr hab) _ _)
  rw [← h, Real.sqrt_sq (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)]

lemma op_iso {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (z x y : I) :
    ∑ j, op p z j x * op p z j y = if x = y then kernelAll p z x else 0 := by
  let w := kernelAll p z
  have h (j : I) : op p z (some j) x * op p z (some j) y =
      (if x = j then if x = y then w x else 0 else 0) -
      (if x = j then w x * w y else 0) -
      (if y = j then w x * w y else 0) + w j * (w x * w y) := by
    unfold op
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (weight_nn hp hp' _ _)]
    simp only [row, weight, w]
    by_cases hx : x = j <;> by_cases hy : y = j
    · subst x; subst y; simp; ring
    · subst x; simp [hy, Ne.symm hy]; ring
    · subst y; simp [hx]; ring
    · simp [hx,hy]
  rw [Fintype.sum_option]
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, mem_univ, ite_true, ← Finset.sum_mul]
  have hw : ∑ i, w i = 1 := k_total p z
  rw [hw]
  simp only [op, weight, row, w, Real.sqrt_one]
  ring

lemma opAll_iso {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (z x y : W n) :
    ∑ j, opAll a b z j x * opAll a b z j y =
      if x = y then ∏ i, kernelAll (a/b) (z i) (x i) else 0 := by
  simp only [opAll, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i j => op (a/b) (z i) j (x i) * op (a/b) (z i) j (y i))]
  simp_rw [op_iso (div_nonneg ha hb.le) ((div_le_one hb).mpr hab)]
  simp only [Fintype.prod_ite_zero, ← funext_iff]

abbrev piece (a b : ℝ) (F : W n → Matrix m r ℝ) (z : W n) (j : R n) :=
  Transfer.frame (opAll a b z) F j

omit [Fintype m] [Fintype r] in
lemma cut_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (L : ℝ) (F : W n → Matrix m r ℝ) (z : W n) (j : R n) (i : m) (k : r) :
    cut a b L F z (j,i) k = if count j ≤ L then piece a b F z j i k else 0 := by
  simp only [cut, Matrix.of_apply, piece, Transfer.frame, Matrix.sum_apply, Matrix.smul_apply,
    opAll_eq ha hab hb, smul_eq_mul, Finset.mul_sum, mul_assoc]

omit [Fintype r] in
lemma gram_cut {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (L : ℝ) (F : W n → Matrix m r ℝ) (z : W n) :
    gram (cut a b L F) z =
      ∑ j with count j ≤ L, (piece a b F z j)ᴴ * piece a b F z j := by
  ext x y
  simp only [gram, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.sum_apply, cut_eq ha hab hb, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : count j ≤ L <;> simp [h]

omit [Fintype r] in
lemma conservation {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (F : W n → Matrix m r ℝ) (z : W n) :
    ∑ j, (piece a b F z j)ᴴ * piece a b F z j = Kmat a b (gram F) z := by
  simp only [piece, Transfer.frame, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    star_trivial, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  unfold Kmat gram
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, opAll_iso ha hab hb]
  simp

omit [Fintype r] in
lemma tail_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (L : ℝ) (F : W n → Matrix m r ℝ) (z : W n) :
    tail a b L F z =
      ∑ j with ¬ count j ≤ L, (piece a b F z j)ᴴ * piece a b F z j := by
  rw [tail, gram_cut ha hab hb, ← conservation ha hab hb, sub_eq_iff_eq_add, add_comm]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

omit [Fintype r] in
theorem tail_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (L : ℝ) (F : W n → Matrix m r ℝ) (z : W n) :
    0 ≤ tail a b L F z := by
  rw [tail_eq ha hab hb]
  exact Finset.sum_nonneg fun j _ =>
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self _)

omit [Fintype r] in
theorem cut_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (L : ℝ) (F : W n → Matrix m r ℝ) (z : W n) :
    gram (cut a b L F) z ≤ Kmat a b (gram F) z :=
  sub_nonneg.mp (tail_nonneg ha hab hb L F z)

end SmoothLift.Switch
