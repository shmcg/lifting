import Lifting.Strengthening.FixedTransfer

/-!
The formulation interface separates certificates from their existence.
For each sign vector the dual certificate may use a new multiplier and a
new nonnegative constant. Assignment slacks are shared. The extra coordinate
for the constant is constructed here for both cones.
-/
noncomputable section
namespace Arbitrary.Fixed
open Finset Matrix
open scoped BigOperators MatrixOrder
open Balanced (Word)
open Balanced.Swap (Mat shift)
variable {n r : ℕ} {M : Word n → Word n → ℝ}

/-- Farkas certificates evaluated at the assignment points. -/
def LPCert (r : ℕ) (M : Word n → Word n → ℝ) : Prop :=
  ∃ (u v : Fin r → Word n → ℝ) (η : Word n → ℝ),
    (∀ i x, 0 ≤ u i x) ∧ (∀ i b, 0 ≤ v i b) ∧ (∀ b, 0 ≤ η b) ∧
    ∀ x b, M x b = η b + ∑ i, u i x * v i b

/-- PSD dual certificates evaluated at the assignment points. -/
def SDPCert (r : ℕ) (M : Word n → Word n → ℝ) : Prop :=
  ∃ (A B : Word n → Mat (Fin r)) (η : Word n → ℝ),
    (∀ x, (A x).PosSemidef) ∧ (∀ b, (B b).PosSemidef) ∧ (∀ b, 0 ≤ η b) ∧
    ∀ x b, M x b = (A x * B b).trace + η b

lemma LPCert.factor (h : LPCert r M) : NNFactor (r+1) M := by
  obtain ⟨u,v,η,hu,hv,hη,he⟩ := h
  let U : Fin (r+1) → Word n → ℝ := Fin.cons (fun _ => 1) u
  let V : Fin (r+1) → Word n → ℝ := Fin.cons η v
  refine ⟨U,V,?_,?_,?_⟩
  · intro i x
    cases i using Fin.cases with
    | zero => simp [U]
    | succ i => simpa [U] using hu i x
  · intro i b
    cases i using Fin.cases with
    | zero => simpa [V] using hη b
    | succ i => simpa [V] using hv i b
  · intro x b
    simp [Fin.sum_univ_succ, U, V, he]

private def joined (A : Mat (Fin r)) (a : ℝ) : Mat (Fin r ⊕ Fin 1) :=
  fromBlocks A 0 0 (of fun _ _ => a)

private lemma joined_psd {A : Mat (Fin r)} {a : ℝ} (hA : A.PosSemidef) (ha : 0 ≤ a) :
    (joined A a).PosSemidef := by
  obtain ⟨D,hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr hA)
  have h := posSemidef_conjTranspose_mul_self (joined D (Real.sqrt a))
  rw [hD, star_eq_conjTranspose]
  have e : ((of fun _ _ : Fin 1 => Real.sqrt a) : Mat (Fin 1))ᴴ *
      (of fun _ _ => Real.sqrt a) = of fun _ _ => a := by
    ext i j
    simp [Matrix.mul_apply, ← sq, Real.sq_sqrt ha]
  simpa only [joined, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, e] using h

private def extend (A : Mat (Fin r)) (a : ℝ) : Mat (Fin (r+1)) :=
  (joined A a).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

private lemma extend_trace (A B : Mat (Fin r)) (a : ℝ) :
    (extend A 1 * extend B a).trace = (A * B).trace + a := by
  unfold extend
  rw [submatrix_mul_equiv]
  have re (T : Mat (Fin r ⊕ Fin 1)) :
      (T.submatrix finSumFinEquiv.symm finSumFinEquiv.symm).trace = T.trace :=
    Fintype.sum_equiv finSumFinEquiv.symm _ _ (fun _ => rfl)
  rw [re, joined, joined, fromBlocks_multiply, trace_fromBlocks]
  simp [Matrix.trace, Matrix.mul_apply]

lemma SDPCert.factor (h : SDPCert r M) : PSDFactor (r+1) M := by
  obtain ⟨A,B,η,hA,hB,hη,he⟩ := h
  refine ⟨fun x => extend (A x) 1, fun b => extend (B b) (η b), ?_, ?_, ?_⟩
  · exact fun x => (joined_psd (hA x) zero_le_one).submatrix _
  · exact fun b => (joined_psd (hB b) (hη b)).submatrix _
  · exact fun x b => (he x b).trans (extend_trace _ _ _).symm


/-- An affine formulation of a table of objectives. Equations are free.
The pencil has codomain E with feasible cone K. The dimension, equations,
pencil and assignment points are common to all columns. -/
def Formulates (E : Type) [AddCommGroup E] [Module ℝ E] (K : E → Prop)
    (F : Word n → Word n → ℝ) (c : ℝ) : Prop :=
  ∃ (p e : ℕ) (A : (Fin p → ℝ) →ᵃ[ℝ] E)
      (eqn : (Fin p → ℝ) →ᵃ[ℝ] (Fin e → ℝ))
      (pt : Word n → (Fin p → ℝ)) (L : Word n → ((Fin p → ℝ) →ᵃ[ℝ] ℝ)),
      (∀ x, eqn (pt x) = 0 ∧ K (A (pt x))) ∧
      (∀ x b, L b (pt x) = F x b) ∧
      ∀ y, eqn y = 0 → K (A y) → ∀ b, L b y ≤ c

def CommonLP (r : ℕ) (F : Word n → Word n → ℝ) (c : ℝ) : Prop :=
  Formulates (Fin r → ℝ) (fun v => ∀ i, 0 ≤ v i) F c

/-- A collection of PSD blocks may be written as a single block-diagonal
pencil of order equal to the sum of block orders. -/
def CommonSDP (r : ℕ) (F : Word n → Word n → ℝ) (c : ℝ) : Prop :=
  Formulates (Mat (Fin r)) Matrix.PosSemidef F c

/-- Statement of the formulation factorization theorem, specialized to
finite objective tables indexed by words, evaluating on assignment points.
FixedFactor proves this statement by affine Farkas and separation. -/
def FormulationFactorization : Prop :=
  ∀ {n r : ℕ} {F : Word n → Word n → ℝ} {c : ℝ},
    (CommonLP r F c → LPCert r (fun x b => c - F x b)) ∧
    (CommonSDP r F c → SDPCert r (fun x b => c - F x b))

theorem FormulationFactorization.ranks (h : FormulationFactorization)
    {F : Word n → Word n → ℝ} {c : ℝ} :
    (CommonLP r F c → NNFactor (r+1) (fun x b => c - F x b)) ∧
    (CommonSDP r F c → PSDFactor (r+1) (fun x b => c - F x b)) :=
  ⟨fun H => ((h (F := F) (r := r) (c := c)).1 H).factor,
    fun H => ((h (F := F) (r := r) (c := c)).2 H).factor⟩

end Arbitrary.Fixed
