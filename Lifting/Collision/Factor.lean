module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Upper bounds on real PSD rank

A dimension bound includes the factorization witnesses. Addition uses a direct
sum, pointwise multiplication uses a Kronecker product, and entrywise squaring
an ordinary rank decomposition gives rank-one PSD matrices as local factors.
-/

@[expose] public section

namespace Collision

variable {X Y : Type} {M N : X → Y → ℝ} {m n : ℕ}

/-- A PSD factorization in dimension at most `n`, allowing arbitrary finite index types. -/
def PSD (M : X → Y → ℝ) (n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ n ∧
  ∃ (P : X → Matrix I I ℝ) (Q : Y → Matrix I I ℝ),
  (∀ x, (P x).PosSemidef) ∧ (∀ y, (Q y).PosSemidef) ∧
  ∀ x y, M x y = ((P x) * (Q y)).trace

namespace PSD
open Matrix
open scoped Kronecker

theorem mono (h : PSD M m) (hle : m ≤ n) : PSD M n := by
  obtain ⟨I,fI,hi,hM⟩ := h
  exact ⟨I,fI,hi.trans hle,hM⟩

theorem zero : PSD (fun _ : X => fun _ : Y => (0 : ℝ)) 0 := by
  refine ⟨Empty, inferInstance, by simp, fun _ => 0, fun _ => 0, fun _ => .zero, fun _ => .zero, ?_⟩
  intro x y
  simp

private theorem block_psd {I J : Type} [Fintype I] [Fintype J]
    {A : Matrix I I ℝ} {D : Matrix J J ℝ} (ha : A.PosSemidef) (hd : D.PosSemidef) :
    (fromBlocks A 0 0 D).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨ha.1.fromBlocks (by simp) hd.1, ?_⟩
  intro x
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, dotProduct,
    Fintype.sum_sum_type]
  exact add_nonneg (ha.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
    (hd.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

theorem add (h : PSD M m) (h' : PSD N n) : PSD (fun x y => M x y + N x y) (m+n) := by
  obtain ⟨I,fI,hi,P,Q,hp,hq,he⟩ := h
  obtain ⟨J,fJ,hj,A,B,ha,hb,hf⟩ := h'
  refine ⟨I ⊕ J, inferInstance, Fintype.card_sum.trans_le (Nat.add_le_add hi hj),
    fun x => fromBlocks (P x) 0 0 (A x), fun y => fromBlocks (Q y) 0 0 (B y),
    fun x => block_psd (hp x) (ha x), fun y => block_psd (hq y) (hb y), ?_⟩
  intro x y
  dsimp only
  rw [he, hf, fromBlocks_multiply, trace_fromBlocks]
  simp

theorem mul (h : PSD M m) (h' : PSD N n) : PSD (fun x y => M x y * N x y) (m*n) := by
  obtain ⟨I,fI,hi,P,Q,hp,hq,he⟩ := h
  obtain ⟨J,fJ,hj,A,B,ha,hb,hf⟩ := h'
  refine ⟨I × J, inferInstance, by rw [Fintype.card_prod]; exact Nat.mul_le_mul hi hj,
    fun x => P x ⊗ₖ A x, fun y => Q y ⊗ₖ B y,
    fun x => (hp x).kronecker (ha x), fun y => (hq y).kronecker (hb y), ?_⟩
  intro x y
  dsimp only
  rw [he, hf, ← mul_kronecker_mul, trace_kronecker]

theorem sumFinset {S : Type} (s : Finset S) (A : S → X → Y → ℝ)
    (h : ∀ i ∈ s, PSD (A i) n) :
    PSD (fun x y => ∑ i ∈ s, A i x y) (s.card*n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (X := X) (Y := Y))
  | @insert a s ha ih =>
    have ht := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mul, Nat.one_mul]
    rw [Nat.add_comm]
    exact (h a (Finset.mem_insert_self a s)).add ht

theorem sum {S : Type} [Fintype S] (A : S → X → Y → ℝ) (h : ∀ s, PSD (A s) n) :
    PSD (fun x y => ∑ s, A s x y) (Fintype.card S*n) := by
  simpa only [Finset.card_univ] using sumFinset Finset.univ A (fun s _ => h s)

theorem rankOne (u : X → ℝ) (v : Y → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    PSD (fun x y => u x * v y) 1 := by
  refine ⟨Unit, inferInstance, by simp,
    fun x => diagonal fun _ => u x, fun y => diagonal fun _ => v y,
    fun x => .diagonal (fun _ => hu x), fun y => .diagonal (fun _ => hv y), ?_⟩
  intro x y
  rw [diagonal_mul_diagonal, trace_diagonal]
  simp

theorem const {r : ℝ} (hr : 0 ≤ r) : PSD (fun _ : X => fun _ : Y => r) 1 := by
  simpa using rankOne (fun _ : X => r) (fun _ : Y => 1) (fun _ => hr) (fun _ => zero_le_one)

theorem square {I : Type} [Fintype I] (u : X → I → ℝ) (v : Y → I → ℝ) :
    PSD (fun x y => (∑ i, u x i * v y i)^2) (Fintype.card I) := by
  have hv (a : I → ℝ) : (vecMulVec a a).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star a
  refine ⟨I, inferInstance, le_rfl, fun x => vecMulVec (u x) (u x),
    fun y => vecMulVec (v y) (v y), fun x => hv _, fun y => hv _, ?_⟩
  intro x y
  dsimp only
  rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul, sq]
  rfl

end PSD
end Collision
