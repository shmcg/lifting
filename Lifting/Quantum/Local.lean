import Lifting.Quantum.Star0
/-! Local Gram profiles and their exact purifications. -/
noncomputable section
namespace Quantum
open Finset Matrix Balanced.Swap
open scoped BigOperators MatrixOrder
variable {n : ℕ} {R J : Type} [Fintype R] [Fintype J]
abbrev Table (n : ℕ) (R : Type) := Input n → Matrix R R ℝ
abbrev Frame (n : ℕ) (J R : Type) := Obs n → Matrix J R ℝ
def avg (A : Table n R) (w : Obs n) := ∑ x, dist w x • A x
def Fits (A : Table n R) (F : Frame n J R) := ∀ w, (F w)ᴴ * F w = avg A w

structure Good (A : Table n R) (F : Frame n J R) (d : ℕ) (D u : ℝ) : Prop where
  fits : Fits A F
  bound : ∀ w, frobSq (F w) ≤ D^2
  low : ∃ H : Frame n J R, (∀ i j, DegreeLT d (fun w => H w i j)) ∧
    (𝔼 w, frobSq (F w-H w)^2) ≤ u^2

def Supply (n d : ℕ) (D u : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] (A : Table n R), (∀ x, (A x).PosSemidef) →
    (∀ x, (A x).trace ≤ D^2) → (Fintype.card R : ℝ) ≤ D →
    ∃ (J : Type) (_ : Fintype J) (F : Frame n J R), Good A F d D u

lemma frobScale (t : ℝ) (A : Matrix J R ℝ) : frobSq (t • A) = t^2*frobSq A := by
  simp [frobSq,mul_pow,Finset.mul_sum]

lemma frobFits {A : Table n R} {F : Frame n J R} (hf : Fits A F)
    {D : ℝ} (ht : ∀ x, (A x).trace ≤ D^2) (w : Obs n) : frobSq (F w) ≤ D^2 := by
  rw [← trace_gram,hf,avg,trace_sum]
  simp only [trace_smul,smul_eq_mul]
  apply (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (ht x) (dist_nn w x))).trans
  rw [← Finset.sum_mul,dist_sum,one_mul]

lemma uniform (f : Obs n → ℝ) :
    (∑ w : Obs n, (∏ i, star.output (w i)) * f w) = 𝔼 w, f w := by
  change (∑ w : Obs n, (∏ _i : Fin n, (1:ℝ)/8) * f w) = _
  rw [Fintype.expect_eq_sum_div_card,← Finset.mul_sum,div_eq_inv_mul]
  simp [Obs,O,Fintype.card_prod]
  rw [div_eq_inv_mul]

set_option maxHeartbeats 800000 in
theorem supply :
    ∃ K k : ℝ, 0 < K ∧ 0 < k ∧ ∀ (n d : ℕ) (D : ℝ), 1 ≤ D →
    Supply n d D (D^2*(D+1)*(K*Real.exp (-k*d))) := by
  classical
  obtain ⟨K,k,hK,hk,h⟩ := @SmoothLift.End.frames star
  refine ⟨K,k,hK,hk,?_⟩
  intro n d D hD R _ A hp ht hr
  have hd : 0 < D := by linarith
  let B := fun x => (D^2)⁻¹ • A x
  have hb (x) : (B x).PosSemidef := (hp x).smul (by positivity : 0 ≤ (D^2)⁻¹)
  have ht' (x) : (B x).trace ≤ 1 := by
    rw [show B x = _ from rfl,trace_smul,smul_eq_mul]
    exact inv_mul_le_iff₀ (by positivity : 0 < D^2) |>.mpr (by simpa using ht x)
  obtain ⟨J,_,F,H,hF,hH,he⟩ := h n d R B hb ht'
  let G : Frame n J R := fun w => D • F w
  have hg : Fits A G := by
    intro w
    dsimp only [G]
    rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,hF,smul_smul,← sq]
    change D^2 • (∑ x, dist w x • B x) = _
    simp only [avg, Finset.smul_sum, B, smul_smul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, mul_inv_cancel₀ (by positivity : D^2 ≠ 0),mul_one]
  refine ⟨J,inferInstance,G,hg,frobFits hg ht,fun w => D • H w,
    fun i j => .smul D (hH i j),?_⟩
  have he' : (𝔼 w : Obs n, frobSq (F w - H w)^2) ≤
      (Fintype.card R + 1 : ℝ)*(K*Real.exp (-k*d))^2 := by
    rw [← uniform]; exact he
  simp only [G,← smul_sub,frobScale,mul_pow,← mul_expect]
  rw [mul_assoc ((D^2)^2), ← mul_pow K]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact he'.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
end Quantum
