module

public import Lifting.Balanced.Smooth.Switch

@[expose] public section

/-! Positivity, unitality and linearity of finite switching operators. -/

noncomputable section
namespace SmoothLift.Switch
set_option linter.concreteInstances false
variable [sys : System]
open Matrix Finset FinalDegree
open scoped MatrixOrder

variable {n : ℕ} {m r : Type} [Fintype m] [Fintype r]
variable {a b : ℝ}

lemma one_kernel (p : ℝ) (z : I) : ∑ i, kernelAll p z i = 1 := by
  cases z with
  | inl x => simp [kernelAll]
  | inr y => exact kernel_one p y

lemma Kmat_prob (a b : ℝ) (z : W n) :
    ∑ x : W n, (∏ i, kernelAll (a/b) (z i) (x i)) = 1 := by
  rw [← Fintype.prod_sum (fun i => kernelAll (a/b) (z i))]
  simp only [one_kernel, Finset.prod_const_one]

lemma Kmat_nonneg (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (z x : W n) : 0 ≤ ∏ i, kernelAll (a/b) (z i) (x i) := by
  have h := div_nonneg ha hb.le
  have h' := sub_nonneg.mpr ((div_le_one hb).mpr hab)
  refine Finset.prod_nonneg fun i _ => ?_
  cases z i <;> cases x i <;> simp [kernelAll, kernel] <;> first | exact mul_nonneg h' (sys.knn _ _) | (split <;> positivity)

omit [Fintype r] in
lemma Kmat_mono (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    {G H : W n → Matrix r r ℝ} (h : G ≤ H) : Kmat a b G ≤ Kmat a b H := by
  intro z
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp (h x)).smul (Kmat_nonneg ha hab hb z x)
omit [Fintype m] [Fintype r] in
lemma Kmat_add (a b : ℝ) (F G : W n → Matrix m r ℝ) :
    Kmat a b (F + G) = Kmat a b F + Kmat a b G := by
  funext z
  simp only [Kmat, Pi.add_apply, smul_add, Finset.sum_add_distrib]

omit [Fintype m] [Fintype r] in
lemma Kmat_sub (a b : ℝ) (F G : W n → Matrix m r ℝ) :
    Kmat a b (F - G) = Kmat a b F - Kmat a b G := by
  funext z
  simp only [Kmat, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

omit [Fintype m] [Fintype r] in
lemma Kmat_smul (a b t : ℝ) (F : W n → Matrix m r ℝ) :
    Kmat a b (t • F) = t • Kmat a b F := by
  funext z
  simp only [Kmat, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => smul_comm _ _ _

def Klinear (a b : ℝ) : (W n → Matrix m r ℝ) →ₗ[ℝ] (W n → Matrix m r ℝ) where
  toFun := Kmat a b
  map_add' := Kmat_add a b
  map_smul' := Kmat_smul a b

omit [Fintype m] [Fintype r] in
lemma Kmat_constant (a b : ℝ) (M : Matrix m r ℝ) :
    Kmat (n := n) a b (fun _ => M) = fun _ => M := by
  funext z
  rw [Kmat, ← Finset.sum_smul, Kmat_prob, one_smul]

omit [Fintype m] [Fintype r] in
lemma Kmat_const (_ha : 0 ≤ a) (_hab : a ≤ b) (_hb : 0 < b) (M : Matrix m r ℝ) :
    Kmat (n := n) a b (fun _ => M) = fun _ => M := Kmat_constant a b M
