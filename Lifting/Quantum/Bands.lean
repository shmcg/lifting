import Lifting.Quantum.Main
import Lifting.Quantum.Cross
/-! Operator estimates for each homogeneous component of a rectangular frame. -/
noncomputable section
namespace Quantum
open Finset Matrix Balanced.Swap Balanced.Swap.Hoeffding
open scoped MatrixOrder BigOperators
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {Ω J R : Type} [Fintype Ω] [Fintype J] [Fintype R] {n : ℕ}
abbrev Sq (R : Type) := Matrix R R ℝ
def gr (A : Matrix J R ℝ) := Aᴴ * A
def quad (A : Sq R) (v : R → ℝ) := Star.star v ⬝ᵥ A *ᵥ v
lemma quad_gr (B : Matrix J R ℝ) (v : R → ℝ) :
    quad (gr B) v = ∑ i, ((B *ᵥ v) i)^2 := by
  rw [quad,gr,← mulVec_mulVec,dotProduct_mulVec,conjTranspose_eq_transpose_of_trivial,
    star_trivial,vecMul_transpose]
  simp only [dotProduct,pow_two]
lemma qle {A B : Sq R} (h : A ≤ B) (v : R → ℝ) : quad A v ≤ quad B v := by
  have ht := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp h)).2 v
  simpa only [sub_mulVec,dotProduct_sub,sub_nonneg] using! ht
lemma fromQuad {A B : Sq R} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ v, quad A v ≤ quad B v) : A ≤ B := by
  rw [Matrix.le_iff,Matrix.posSemidef_iff_dotProduct_mulVec]
  exact ⟨hb.posSemidef.isHermitian.sub ha.posSemidef.isHermitian,fun v => by
    rw [sub_mulVec,dotProduct_sub,sub_nonneg]; exact h v⟩
lemma qsmul (A : Sq R) (v : R → ℝ) (t : ℝ) :
    quad (t • A) v = t * quad A v := by simp [quad,smul_mulVec,dotProduct_smul]
lemma qsum {I : Type} [Fintype I] (A : I → Sq R) (v : R → ℝ) :
    quad (∑ i, A i) v = ∑ i, quad (A i) v := by simp [quad,sum_mulVec,dotProduct_sum]
lemma gps (A : Matrix J R ℝ) : 0 ≤ gr A := (posSemidef_conjTranspose_mul_self _).nonneg
lemma ps {A : Sq R} {t : ℝ} (ha : 0 ≤ A) (h : 0 ≤ t) : 0 ≤ t • A :=
  (ha.posSemidef.smul h).nonneg
lemma gram_mul {I : Type} (A : Matrix J R ℝ) (B : Matrix R I ℝ) :
    gr (A*B) = Bᴴ * gr A * B := by simp [gr,Matrix.mul_assoc]
lemma gram_dominated {A B : Sq R} (h : A ≤ B) (T : Sq R) :
    Tᴴ * A * T ≤ Tᴴ * B * T := SmoothLift.Polar.sandwich h T

def band (p : Ω → ℝ) (F : (Fin n → Ω) → Matrix J R ℝ) (k : ℕ) (x : Fin n → Ω) :=
  Matrix.of fun i j => level p k (fun y => F y i j) x
def poly (f : ℕ → Matrix J R ℝ) (N : ℕ) (t : ℝ) :=
  ∑ k ∈ range N, t^k • f k
lemma band_eval (p : Ω → ℝ) (F : (Fin n → Ω) → Matrix J R ℝ) (k : ℕ)
    (x : Fin n → Ω) (v : R → ℝ) (i : J) :
    (band p F k x *ᵥ v) i = level p k (fun w => (F w *ᵥ v) i) x := by
  simp only [band,Matrix.of_apply,mulVec,dotProduct,level,proj,Finset.sum_mul,
    Finset.mul_sum,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma band_one (p : Ω → ℝ) (hp : ∑ a, p a = 1)
    (F : (Fin n → Ω) → Matrix J R ℝ) (x : Fin n → Ω) :
    poly (fun k => band p F k x) (n+1) 1 = F x := by
  ext i j; simp [poly,band,Matrix.sum_apply,reconstruction p hp]

lemma band_bound (p : Ω → ℝ) (h0 : ∀ a, 0 ≤ p a) (hp : ∑ a, p a = 1)
    (F : (Fin n → Ω) → Matrix J R ℝ) (U : Sq R) (hu : 0 ≤ U)
    (hf : ∀ w, gr (F w) ≤ U)
    (x : Fin n → Ω) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    gr (poly (fun k => band p F k x) (n+1) t) ≤ U := by
  classical
  apply fromQuad (gps _) hu
  intro v
  rw [quad_gr]
  simp only [poly,sum_mulVec,smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    band_eval,generating]
  let w (y : W n Ω) := ∏ i, mix p t (x i) (y i)
  have hw (y : W n Ω) : 0 ≤ w y := by
    apply prod_nonneg
    intro i _
    unfold mix
    split <;> nlinarith [mul_nonneg (sub_nonneg.mpr ht') (h0 (y i))]
  have hm : ∑ y, w y = 1 := by
    unfold w
    rw [← Fintype.prod_sum (fun i => mix p t (x i))]
    apply prod_eq_one
    intro i _
    simp [mix,sum_add_distrib, ← mul_sum,sum_sub_distrib,hp]
  refine le_trans (sum_le_sum fun i _ => sq_avg w (fun y => (F y *ᵥ v) i) hw hm) ?_
  rw [sum_comm]
  simp only [← Finset.mul_sum,← quad_gr]
  exact (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (qle (hf y) v) (hw y)).trans_eq
    (by rw [← Finset.sum_mul,hm,one_mul])


end Quantum
namespace SmoothLift
open Quantum Finset Matrix Switch Reconstruct FinalDegree
open scoped MatrixOrder
set_option linter.concreteInstances false
set_option maxHeartbeats 1200000
variable [sys : System] {n : ℕ} {J H : Type} [Fintype J] [Fintype H] [DecidableEq H]
lemma cutBands {a b L : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (T : W n → Matrix J H ℝ) (hT : gram T ≤ 1) (k : ℕ) (hk : k < n+1) :
    (∑ x, μ b x • gr (band (law b) (cut a b L T) k x)) ≤
      Real.exp (L-rate a b*k) • (1 : Sq H) := by
  have mb := Tensor.mass_nonneg (fun _ : Fin n => law_nn (ha.trans hab).le hb)
  have ma := Tensor.mass_nonneg (fun _ : Fin n => law_nn ha.le (hab.le.trans hb))
  apply fromQuad (sum_nonneg fun x _ => ps (gps _) (mb x)) (ps zero_le_one (by positivity))
  intro v
  rw [qsum,qsmul]
  let f (i : J) (w : W n) := (T w *ᵥ v) i
  have ev (w : W n) (j : R n × J) :
      (cut a b L T w *ᵥ v) j = clip a b L (f j.2) w j.1 := by
    simp only [cut,mulVec,dotProduct,Matrix.of_apply,clip,f]
    split
    · simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]; rw [sum_comm]
    · simp
  have ht : (∑ x, μ a x * ∑ i, (f i x)^2) ≤ quad (1 : Sq H) v := by
    apply (sum_le_sum (g:=fun x => μ a x * quad (1 : Sq H) v) fun x _ =>
      mul_le_mul_of_nonneg_left (by rw [← show quad (gr (T x)) v = _ from quad_gr (T x) v]
                                    exact qle (hT x) v) (ma x)).trans
    rw [← Finset.sum_mul,muSum,one_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)
  simp only [qsmul,quad_gr,band_eval,ev,Fintype.sum_prod_type]
  simp_rw [show ∀ w : W n, (∑ j : R n, ∑ i : J,
    (Balanced.Swap.Hoeffding.level (law b) k (fun y => clip a b L (f i) y j) w)^2) =
    ∑ i : J, ∑ j : R n, (Balanced.Swap.Hoeffding.level (law b) k
      (fun y => clip a b L (f i) y j) w)^2 from fun _ => sum_comm]
  simp only [Finset.mul_sum]
  rw [sum_comm, sum_comm (f:=fun (x : W n) (i : J) =>
      Real.exp (L-rate a b*k) * (μ a x * (f i x)^2))]
  refine sum_le_sum fun i _ => le_trans ?_ (by
    simpa only [Finset.mul_sum] using high_bound ha hab hb L k (f i))
  rw [sum_comm,sum_comm (f:=fun (x : W n) (j : R n) =>
    μ b x * (clip a b L (f i) x j - low a b L k (f i) x j)^2)]
  exact sum_le_sum fun j _ => Balanced.Swap.Hoeffding.best (law b)
    (law_nn (ha.trans hab).le hb) (law_one b) _ _ hk
    (Balanced.Swap.degree_convert (low_degree k (f i) j))
end SmoothLift
