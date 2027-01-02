module

public import Lifting.Balanced.Smooth.Transfer
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-! # Matrix version of the switched conditional transfer estimate -/

noncomputable section
namespace SmoothLift.Transfer

open Matrix Finset Real Tensor
open scoped MatrixOrder

variable {m r X Y : Type*} [Fintype m] [Fintype r] [Fintype X]

def frame (A : Y → X → ℝ) (F : X → Matrix m r ℝ) (y : Y) : Matrix m r ℝ :=
  ∑ x, A y x • F x

private lemma gram_dot (B : Matrix m r ℝ) (v : r → ℝ) :
    star v ⬝ᵥ (Bᴴ * B) *ᵥ v = ∑ i, ((B *ᵥ v) i)^2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, conjTranspose_eq_transpose_of_trivial,
    star_trivial, vecMul_transpose]
  simp only [dotProduct, pow_two]

/-- Any finite scalar squared-norm bound for a real linear map also controls
the rectangular matrix-valued input in the Loewner order. -/
theorem gram_transfer (A : Y → X → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (T : Finset Y) (c : ℝ)
    (h : ∀ f : X → ℝ, (∑ y ∈ T, q y * (∑ x, A y x * f x)^2) ≤
      c * ∑ x, p x * (f x)^2)
    (F : X → Matrix m r ℝ) :
    (∑ y ∈ T, q y • ((frame A F y)ᴴ * frame A F y)) ≤
      c • ∑ x, p x • ((F x)ᴴ * F x) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · unfold Matrix.IsHermitian
    simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_sum,
      conjTranspose_mul, conjTranspose_conjTranspose, star_trivial]
  intro v
  simp only [sub_mulVec, dotProduct_sub, sub_nonneg, smul_mulVec, sum_mulVec,
    dotProduct_smul, dotProduct_sum, gram_dot, smul_eq_mul]
  have hc := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => h (fun x => (F x *ᵥ v) i))
  simp only [frame, sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum] at hc ⊢
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  exact hc

/-- Products of the two-stage single-coordinate rows. -/
def coeff {n : ℕ} (w : Fin n → X → ℝ) (p q : Fin n → ℝ)
    (y : Fin n → Row X × Row X) (x : Fin n → Option X) : ℝ :=
  ∏ i, mat (w i) (p i) (q i) (y i) (x i)

/-- Conditional transfer (1). For each final word the law w and the choice
of branches are fixed. A deterministic X-branch has w a point mass,
p=0 and q=1. For a Y-branch w is the conditional X law. -/
theorem matrix_transfer {n : ℕ} (w : Fin n → X → ℝ)
    (hw : ∀ i, ∑ x, w i x = 1) (hw0 : ∀ i x, 0 ≤ w i x)
    (p q : Fin n → ℝ) {a b c h ε u L L' P : ℝ}
    (ha : 1/4 ≤ a) (hab : a < b) (hbc : b < c)
    (hh : 0 < h) (hh' : h ≤ b-a) (hu : u = (c-b)*(1/h+4))
    (branch : ∀ i, (p i = a/b ∧ q i = b/c) ∨ (p i = 0 ∧ q i = 1))
    (he : 0 < ε) (he' : ε ≤ 1/8)
    (hP : 0 ≤ P) (hL : L ≤ P) (hL' : (1+8*ε)*u*P ≤ L')
    (T : Finset (Fin n → Row X × Row X))
    (hT : ∀ y ∈ T, (∑ i, mark (y i).1) ≤ L ∧ L' ≤ ∑ i, mark (y i).2)
    (F : (Fin n → Option X) → Matrix m r ℝ) :
    (∑ y ∈ T, mass (fun i => outWeight (w i) (p i) (q i)) y •
       ((frame (coeff w p q) F y)ᴴ * frame (coeff w p q) F y)) ≤
    exp (-(ε^2)*P*min 1 u) •
      ∑ x, mass (fun i => mix (w i) (q i*p i)) x • ((F x)ᴴ * F x) := by
  have ha0 : 0 < a := by linarith
  have hb := ha0.trans hab
  have hc := hb.trans hbc
  have hu0 : 0 < u := by
    rw [hu]
    exact mul_pos (sub_pos.mpr hbc) (by positivity)
  have bounds (i : Fin n) : 0 ≤ p i ∧ p i < 1 ∧ 0 < q i ∧ q i ≤ 1 ∧
      (1-q i)/(q i*(1-p i)) + (1-q i) ≤ u := by
    rcases branch i with ⟨ep,eq⟩ | ⟨ep,eq⟩
    · rw [ep,eq,hu]
      exact ⟨(div_pos ha0 hb).le, (div_lt_one hb).mpr hab, div_pos hb hc,
         (div_le_one hc).mpr hbc.le, Local.ratio_cost ha hab hbc hh hh'⟩
    · simp [ep,eq,hu0.le]
  exact gram_transfer (coeff w p q) (fun x => mass (fun i => mix (w i) (q i*p i)) x)
    (fun y => mass (fun i => outWeight (w i) (p i) (q i)) y) T _
    (conditional_transfer w hw hw0 p q (fun i => (bounds i).1)
      (fun i => (bounds i).2.1) (fun i => (bounds i).2.2.1)
      (fun i => (bounds i).2.2.2.1) he he' hu0 (fun i => (bounds i).2.2.2.2)
      hP hL hL' T hT) F

end SmoothLift.Transfer
