import Lifting.Quantum.Cost
noncomputable section
namespace Quantum
open Finset Matrix Balanced Balanced.Swap Balanced.Interp Real
open scoped MatrixOrder BigOperators
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {n N d : ℕ} {I J R : Type} [Fintype I] [Fintype J] [Fintype R] [DecidableEq R]
  {δ L e : ℝ} {U V : Sq R}

def test (v : Vec (Obs n × I × J)) (z : Word n) (F : Frame n I R) (G : Frame n J R) :=
  ip v (pack (wave F G z))
lemma testL (v : Vec (Obs n × I × J)) (z : Word n) (P : ℕ → Frame n I R)
    (G : Frame n J R) (t : ℝ) :
    test v z (series P t) G = ∑ i ∈ range (n+1), test v z (P i) G * t^i := by
  simp only [test,ip,pack,wave,pair,series,poly,Matrix.sum_mul,Matrix.smul_mul,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma testR (v : Vec (Obs n × I × J)) (z : Word n) (F : Frame n I R)
    (Q : ℕ → Frame n J R) (t : ℝ) :
    test v z F (series Q t) = ∑ j ∈ range (n+1), test v z F (Q j) * t^j := by
  simp only [test,ip,pack,wave,pair,series,poly,conjTranspose_sum,conjTranspose_smul,star_trivial,
    Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma sideSum {a : ℕ → ℕ → ℝ} {H : ℝ} (hδ : 0 < δ) (hh : 0 ≤ H)
    (hs : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ i, i < N →
      (∑ j ∈ range N, a i j * t^j)^2 ≤ H * exp (L-16*δ*i)) :
    Cross.Side N a δ (√(H*exp L) * geom δ) := by
  intro t h0 h1
  apply le_trans _ (mul_le_mul_of_nonneg_left (geom_bound hδ N) (sqrt_nonneg _))
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,sq_abs,mul_pow,sq_sqrt (by positivity)]
  apply (mul_le_mul_of_nonneg_right (hs t h0 h1 i (mem_range.mp hi)) (sq_nonneg _)).trans_eq
  rw [← exp_natCast_mul,← exp_natCast_mul,← exp_natCast_mul,← exp_natCast_mul,
      mul_assoc,mul_assoc H,← exp_add,← exp_add]
  congr 2
  push_cast; ring

variable {P : ℕ → Frame n I R} {Q : ℕ → Frame n J R}
def approxWave (P : ℕ → Frame n I R) (Q : ℕ → Frame n J R)
    (δ : ℝ) (d : ℕ) (z : Word n) : Wave n (I × J) :=
  fun w p => ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
    wave (P i) (Q j) z w p * coeff δ d (i+j)
lemma testApprox (v : Vec (Obs n × I × J)) (z : Word n) :
    ip v (pack (approxWave P Q δ d z)) = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
    test v z (P i) (Q j) * coeff δ d (i+j) := by
  simp only [ip,pack,approxWave,test,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm
lemma self (v : Vec I) : 0 ≤ ip v v := sum_nonneg fun _ _ => mul_self_nonneg _
lemma cs (v x : Vec I) : ip v x ^ 2 ≤ ip v v * ip x x := by
  simpa only [ip,pow_two] using sum_mul_sq_le_sq_mul_sq univ v x
def tailCost (δ L : ℝ) (d : ℕ) :=
  geom δ ^ 2 * (1-ratio δ)⁻¹ ^ 2 * exp L * (ratio δ ^ d)^2
lemma waveCost (hδ : 0 < δ) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hp : Shape P U (16*δ) L) (hq : Shape Q V (16*δ) L) (z : Word n) (d : ℕ) :
    err (pack (wave (series P 1) (series Q 1) z)) (pack (approxWave P Q δ d z))
      ≤ tailCost δ L d * dot U V := by
  let v := pack (wave (series P 1) (series Q 1) z) - pack (approxWave P Q δ d z)
  let a (i j : ℕ) := test v z (P i) (Q j)
  let H := ip v v * dot U V
  have hH : 0 ≤ H := mul_nonneg (self _) (dnn hu hv)
  let B := √(H*exp L) * geom δ
  have left : Cross.Side (n+1) a δ B := by
    refine sideSum hδ hH fun t h0 h1 i hi => ?_
    unfold a; rw [← testR]
    apply (cs v _).trans
    have h := sideL (hp.decay i hi) (hq.cap t h0 h1) hv z
    rw [ds] at h
    exact (mul_le_mul_of_nonneg_left h (self v)).trans_eq (by unfold H; ring)
  have right : Cross.Side (n+1) (fun i j => a j i) δ B := by
    refine sideSum hδ hH fun t h0 h1 i hi => ?_
    unfold a; rw [← testL]
    apply (cs v _).trans
    have h := sideR (hp.cap t h0 h1) (hq.decay i hi) hu z
    rw [ds,dc V U] at h
    exact (mul_le_mul_of_nonneg_left h (self v)).trans_eq (by unfold H; ring)
  have hh := Cross.scalar hδ left right (mul_nonneg (sqrt_nonneg _) (geom_pos hδ).le) d
  have he : ip v v = (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), a i j) -
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), a i j * coeff δ d (i+j) := by
    conv_lhs => arg 2; unfold v
    rw [ipSub,testApprox,← test, testL]
    simp only [testR,one_pow,mul_one,a]
  rw [← he,abs_of_nonneg (self _)] at hh
  change err _ _ ≤ _
  rw [show err (pack (wave (series P 1) (series Q 1) z)) (pack (approxWave P Q δ d z)) =
    ip v v by simp only [v,ip,err,Pi.sub_apply,pow_two]]
  rcases (self v).eq_or_lt with h|h
  · rw [← h]; exact mul_nonneg (by unfold tailCost; positivity) (dnn hu hv)
  apply le_of_mul_le_mul_left _ h
  rw [← sq]
  apply (pow_le_pow_left₀ h.le hh 2).trans_eq
  unfold B
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity)]
  unfold H tailCost; ring
end Quantum
