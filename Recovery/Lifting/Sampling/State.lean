import Lifting.Sampling.Orthogonal

/-!
# Purified protocols without inputs

A pure state is a complex amplitude matrix on a pair of local registers.
The parties begin in a product state and may apply local isometries for free.
A message transfers a tensor factor of one register to the other register.
Private work space can be left in the registers at the end.
-/
noncomputable section
namespace Arbitrary.Sampling
open Finset
open scoped Matrix

variable {I J K L M : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M]
  {q c : ℕ}

/-- A complex linear operation preserving the squared norm of every local state. -/
def LocalIso (W : Matrix K I ℂ) : Prop :=
  ∀ v : I → ℂ, (∑ k, Complex.normSq (∑ i, W k i * v i)) = ∑ i, Complex.normSq (v i)

/-- Moving a register M in either direction costs c qubits when its dimension
fits in c qubits. A product state can have arbitrary local register sizes. -/
inductive Prepared : {I J : Type} → [Fintype I] → [Fintype J] → ℕ → Matrix I J ℂ → Prop where
  | product {I J : Type} [Fintype I] [Fintype J] (u : I → ℂ) (v : J → ℂ)
      (hu : ∑ i, Complex.normSq (u i) = 1) (hv : ∑ j, Complex.normSq (v j) = 1) :
      Prepared 0 (Matrix.of fun i j => u i * v j)
  | left {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {q : ℕ}
      {D : Matrix I J ℂ} (h : Prepared q D) (W : Matrix K I ℂ) (hw : LocalIso W) :
      Prepared q (W * D)
  | right {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {q : ℕ}
      {D : Matrix I J ℂ} (h : Prepared q D) (W : Matrix K J ℂ) (hw : LocalIso W) :
      Prepared q (D * Wᵀ)
  | send {I J M : Type} [Fintype I] [Fintype J] [Fintype M] {q c : ℕ}
      {D : Matrix (I × M) J ℂ} (h : Prepared q D) (hd : Fintype.card M ≤ 2^c) :
      Prepared (q + c) (Matrix.of fun (i : I) (p : M × J) => D (i, p.1) p.2)
  | receive {I J M : Type} [Fintype I] [Fintype J] [Fintype M] {q c : ℕ}
      {D : Matrix I (M × J) ℂ} (h : Prepared q D) (hd : Fintype.card M ≤ 2^c) :
      Prepared (q + c) (Matrix.of fun (p : I × M) (j : J) => D p.1 (p.2, j))

variable {D : Matrix I J ℂ}

theorem Prepared.normalized (h : Prepared q D) :
    (∑ i, ∑ j, Complex.normSq (D i j)) = 1 := by
  induction h with
  | product u v hu hv =>
    simp only [Matrix.of_apply, Complex.normSq_mul, ← mul_sum, hv, mul_one, hu]
  | @left _ J _ _ _ _ _ D h W hw ih =>
    rw [sum_comm] at ih ⊢
    refine Eq.trans ?_ ih
    exact sum_congr rfl fun j _ => hw (fun i => D i j)
  | @right _ _ _ _ _ _ _ D h W hw ih =>
    refine Eq.trans ?_ ih
    refine sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm (D i _)]
    exact hw (D i)
  | send _ _ ih => simpa only [Fintype.sum_prod_type, Matrix.of_apply] using ih
  | receive _ _ ih => simpa only [Fintype.sum_prod_type, Matrix.of_apply] using ih

/-- A c-qubit transfer can multiply the number of product terms by at most 2^c. -/
theorem Prepared.factor (h : Prepared q D) :
    ∃ (R : Type) (_ : Fintype R) (A : I → R → ℂ) (B : J → R → ℂ),
      Fintype.card R ≤ 2^q ∧ (∀ i j, D i j = ∑ r, A i r * B j r) := by
  classical
  induction h with
  | product u v hu hv =>
    refine ⟨Unit, inferInstance, fun i _ => u i, fun j _ => v j, by simp, ?_⟩
    intro i j
    simp
  | left h W hw ih =>
    obtain ⟨R, _, A, B, hr, he⟩ := ih
    refine ⟨R, inferInstance, fun k r => ∑ i, W k i * A i r, B, hr, ?_⟩
    intro k j
    simp only [Matrix.mul_apply, he, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  | right h W hw ih =>
    obtain ⟨R, _, A, B, hr, he⟩ := ih
    refine ⟨R, inferInstance, A, fun k r => ∑ j, B j r * W k j, hr, ?_⟩
    intro i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, he, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  | send h hd ih =>
    obtain ⟨R, _, A, B, hr, he⟩ := ih
    refine ⟨R × _, inferInstance, fun i p => A (i, p.2) p.1,
      fun j p => if j.1 = p.2 then B j.2 p.1 else 0, ?_, ?_⟩
    · rw [Fintype.card_prod, pow_add]
      exact Nat.mul_le_mul hr hd
    · intro i j
      simp [Matrix.of_apply, he, Fintype.sum_prod_type, mul_ite]
  | receive h hd ih =>
    obtain ⟨R, _, A, B, hr, he⟩ := ih
    refine ⟨R × _, inferInstance, fun i p => if i.2 = p.2 then A i.1 p.1 else 0,
      fun j p => B (p.2, j) p.1, ?_, ?_⟩
    · rw [Fintype.card_prod, pow_add]
      exact Nat.mul_le_mul hr hd
    · intro i j
      simp [Matrix.of_apply, he, Fintype.sum_prod_type, ite_mul]

end Arbitrary.Sampling
