import Lifting.Quantum.Bands
noncomputable section
namespace SmoothLift.End
open Quantum Finset Matrix Switch FinalDegree Projection Balanced.Swap
open scoped MatrixOrder
set_option maxHeartbeats 1600000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [sys : System] {n : ℕ} {J H : Type} [Fintype J] [Fintype H] [DecidableEq H]
abbrev Draw (n : ℕ) := Fin n → Y → I
def pull (b : ℝ) (F : W n → Matrix J H ℝ) :=
  stack (fun s : Draw n => ∏ i, ∏ y, kernel b y (s i y)) (fun s i y => s i y) F
def mixG (b : ℝ) (A : W n → Sq H) (w : Fin n → Y) :=
  ∑ x : W n, (∏ i, kernel b (w i) (x i)) • A x
variable {a b L η δ : ℝ}
lemma kn (hb : 0 < b) (hb' : b ≤ 1) (y : Y) (z : I) : 0 ≤ kernel b y z := by
  cases z with
  | inl x => exact mul_nonneg (sub_nonneg.mpr hb') (sys.knn _ _)
  | inr y => simp only [FinalDegree.kernel]; split <;> positivity
lemma pullG (hb : 0 < b) (hb' : b ≤ 1) (F : W n → Matrix J H ℝ) (w : Fin n → Y) :
    gr (pull b F w) = mixG b (gram F) w := by
  let q := fun (_ : Fin n) (v : Y → I) => ∏ y, kernel b y (v y)
  have hm (i : Fin n) (y : Y) (z : I) :
      (∑ v : Y → I, if v y = z then q i v else 0) = kernel b y z :=
    sample_table (kernel b) (kernel_one b) y z
  have hq (s : Draw n) : 0 ≤ ∏ i, q i (s i) :=
    prod_nonneg fun i _ => prod_nonneg fun y _ => kn hb hb' y _
  unfold gr pull
  rw [stacked_gram _ hq]
  ext i j
  simpa only [mixG,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Projection.image,hm] using!
    independent_draw q (fun i s => s (w i)) (fun x => gram F x i j)
lemma mixBound (hb : 0 < b) (hb' : b ≤ 1) {A B : W n → Sq H} (h : A ≤ B) :
    mixG b A ≤ mixG b B := fun _w => sum_le_sum fun x _ =>
  mono_smul_psd (h x) (prod_nonneg fun _i _ => kn hb hb' _ _)
lemma mixC (b : ℝ) (U : Sq H) (w : Fin n → Y) :
    mixG b (fun _ => U) w = U := by
  rw [mixG,← Finset.sum_smul,← Fintype.prod_sum (fun i => kernel b (w i))]
  simp only [kernel_one,prod_const_one,one_smul]
lemma mixSum (b : ℝ) (A : W n → Sq H) :
    (∑ w : Fin n → Y, (∏ i, sys.output (w i)) • mixG b A w) = ∑ x, Reconstruct.μ b x • A x := by
  simp only [mixG,Finset.smul_sum,smul_smul,← Finset.prod_mul_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_smul,← Fintype.prod_sum (fun i y => sys.output y * kernel b y (x i))]
  simp only [earlier_law]; rfl
lemma pullP (b : ℝ) (P : ℕ → W n → Matrix J H ℝ) (t : ℝ) (w : Fin n → Y) :
    poly (fun k => pull b (P k) w) (n+1) t =
    pull b (fun x => poly (fun k => P k x) (n+1) t) w := by
  ext i j
  simp only [poly,pull,Projection.stack,Matrix.sum_apply,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  exact sum_congr rfl fun k _ => by ring
end SmoothLift.End
