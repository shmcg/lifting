import Lifting.Quantum.Product
import Lifting.Quantum.Star
/-! Equality of the Gram matrices before and after actually sending a register. -/
noncomputable section
namespace Quantum
open Finset Matrix Balanced Balanced.Swap
open scoped BigOperators MatrixOrder
set_option maxHeartbeats 800000
variable {n d : ℕ} {D u : ℝ} {R I J M : Type} [Fintype R] [Fintype I] [Fintype J]
  [Fintype M] [DecidableEq M]

def dot (A B : Matrix R R ℝ) := ∑ i, ∑ j, A i j * B i j
def link (A : Table n R) (G : Frame n J R) (z t : Word n) :=
  𝔼 w, dot (avg A w) ((G (turn z w))ᴴ * G (turn t w))

lemma dotWave (F : Matrix I R ℝ) (G K : Matrix J R ℝ) :
    (∑ p : I × J, pair F G p.1 p.2 * pair F K p.1 p.2) =
      dot (Fᴴ*F) (Gᴴ*K) := by
  simp only [pair,dot,Fintype.sum_prod_type,Matrix.mul_apply,conjTranspose_apply,star_trivial]
  simp_rw [Finset.sum_mul_sum]
  conv_lhs =>
    arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

lemma wave_ip {A : Table n R} {F : Frame n I R} (h : Fits A F)
    (G : Frame n J R) (z t : Word n) :
    ip (pack (wave F G z)) (pack (wave F G t)) = link A G z t := by
  rw [pack_ip]
  unfold link wave
  unfold Fits at h; simp_rw [dotWave,h]

def carry (M : Type) [DecidableEq M] (B : Table n R) : Table n (R × M) :=
  fun y => Matrix.of fun a b => if a.2 = b.2 then B y a.1 b.1 else 0
def receive (M : Type) [DecidableEq M] (G : Frame n J R) : Frame n (J × M) (R × M) :=
  fun w => Matrix.of fun a b => if a.2 = b.2 then G w a.1 b.1 else 0

omit [Fintype R] in
lemma receive_cross (G : Frame n J R) (w v : Obs n) (a b : R × M) :
    ((receive M G w)ᴴ * receive M G v) a b =
    if a.2 = b.2 then ((G w)ᴴ * G v) a.1 b.1 else 0 := by
  simp only [receive,Matrix.mul_apply,conjTranspose_apply,star_trivial,
    Fintype.sum_prod_type,Matrix.of_apply,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  split <;> simp_all

omit [Fintype R] in
lemma receiveFits {B : Table n R} {G : Frame n J R} (h : Fits B G) :
    Fits (carry M B) (receive M G) := by
  intro w
  ext a b
  rw [receive_cross,h]
  simp only [avg,carry,Matrix.sum_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
  split <;> simp_all

lemma receive_err (G K : Frame n J R) (w : Obs n) :
    frobSq (receive M G w-receive M K w) = Fintype.card M * frobSq (G w-K w) := by
  simp only [frobSq,Fintype.sum_prod_type,receive,Matrix.sub_apply,Matrix.of_apply,
    ite_sub_ite,sub_self,ite_pow,zero_pow (by decide : 2 ≠ 0),sum_ite_eq,mem_univ,
    ite_true,sum_const,card_univ,nsmul_eq_mul,Finset.mul_sum]

lemma receiveGood {B : Table n R} {G : Frame n J R} (h : Good B G d D u)
    (hd : 1 ≤ D) (hm : (Fintype.card M : ℝ) ≤ D) :
    Good (carry M B) (receive M G) d (D^2) (D*u) := by
  refine ⟨receiveFits h.fits,fun w => ?_,?_⟩
  · have he := receive_err (M:=M) G 0 w
    have hz : receive M (0 : Frame n J R) = 0 := by ext; simp [receive]
    rw [hz,Pi.zero_apply,Pi.zero_apply,sub_zero,sub_zero] at he
    rw [he,sq (D^2)]
    exact mul_le_mul (by nlinarith) (h.bound w) (frobSq_nonneg _) (sq_nonneg _)
  obtain ⟨K,hK,hk⟩ := h.low
  refine ⟨receive M K,fun i j => ?_,?_⟩
  · simp only [receive,Matrix.of_apply]
    by_cases he : i.2 = j.2
    · simp only [he,ite_true]; exact hK _ _
    · simp only [he,ite_false]; exact .zero
  simp only [receive_err,mul_pow,← mul_expect]
  exact mul_le_mul (by gcongr) hk (expect_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

def Sends (A : Table n R) (T : Table n (R × M)) :=
  ∀ x i j, ∑ m, T x (i,m) (j,m) = A x i j

omit [Fintype R] [DecidableEq M] in
lemma Sends.avg_eq {A : Table n R} {T : Table n (R × M)} (h : Sends A T)
    (w : Obs n) (i j : R) :
    ∑ m, avg T w (i,m) (j,m) = avg A w i j := by
  simp only [avg,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [sum_comm]
  unfold Sends at h
  simp only [← Finset.mul_sum,h]

lemma Sends.transfer {A : Table n R} {T : Table n (R × M)} (h : Sends A T)
    (G : Frame n J R) (z t : Word n) :
    link T (receive M G) z t = link A G z t := by
  refine expect_congr rfl fun w _ => ?_
  simp only [dot,Fintype.sum_prod_type,receive_cross,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← Finset.sum_mul,h.avg_eq]
end Quantum
