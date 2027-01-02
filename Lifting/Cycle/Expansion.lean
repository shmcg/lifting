module
public import Lifting.Cycle.Projection
public import Lifting.Cycle.Degree

/-!
# From a selected projection to rank-one weights

Pushing the two factors forward separately treats repeated rows and columns
with their correct multiplicities. No inverse to either restriction is needed.
-/

@[expose] public section
noncomputable section
namespace AlgebraicCycle
open Finset FourBit.Algebra

variable {X Y N K : Type*} [Field K]
def word (g : X → Y → Bool) (x : N → X) (y : N → Y) : Cube N :=
  fun i => g (x i) (y i)

section Finite
variable [Fintype X] [Fintype Y] [Fintype N] [DecidableEq N]

/-- Fiberwise summation against a product of field-valued weights. -/
def profile (g : X → Y → Bool) (a : (N → X) → K) (b : (N → Y) → K)
    (M : (N → X) → (N → Y) → K) (z : Cube N) : K :=
  ∑ x, ∑ y, a x * (b y * (if word g x y = z then M x y else 0))

theorem profile_sum {J : Type*} [Fintype J] (g : X → Y → Bool)
    (a : (N → X) → K) (b : (N → Y) → K) (M : J → (N → X) → (N → Y) → K)
    (z : Cube N) :
    profile g a b (fun x y => ∑ j, M j x y) z = ∑ j, profile g a b (M j) z := by
  unfold profile
  rw [sum_comm (s := (univ : Finset J))]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases h : word g x y = z <;> simp [h,mul_sum]
end Finite

section Push
variable {U V : Type*} [Fintype U] [Fintype V]
def push (f : U → V) (a : U → K) (x : V) : K := by
  classical
  exact ∑ u, if f u = x then a u else 0

theorem push_sum (f : U → V) (a : U → K) (b : V → K) :
    (∑ v, push f a v * b v) = ∑ u, a u * b (f u) := by
  classical
  unfold push
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

variable [DecidableEq U]
def entry (L : (U → K) →ₗ[K] K) (x : U) := L (Pi.single x 1)

theorem entry_sum (L : (U → K) →ₗ[K] K) (u : U → K) :
    (∑ x, entry L x * u x) = L u := by
  have h : ∑ x, u x • (Pi.single x 1 : U → K) = u := by
    ext y
    simp [Finset.sum_apply, Pi.single_apply]
  have h' := congrArg L h
  simpa [map_sum, entry, mul_comm] using h'
end Push

namespace Scheme
variable {S A B T J : Type*} {U V I H : Type} {g : X → Y → Bool} {l : ℝ}
  [Fintype S] [Fintype T] [Zero T] [DecidableEq T] [DecidableEq A] [DecidableEq B]
  [Fintype N] [DecidableEq N] [Fintype J]
  [Fintype U] [Fintype V] [DecidableEq I] [DecidableEq H]
variable (D : Scheme g K l S A B T U V I H)

def rowMask (s : N → S) (x : N → U) := ∏ n, D.lm (s n) (x n)
def colMask (s : N → S) (y : N → V) := ∏ n, D.rm (s n) (y n)
def poly (s : N → S) (k : N → T) (z : Cube N) := ∏ n, D.coef (s n) (k n) (z n)

theorem mask (s : N → S) (x : N → U) (y : N → V) (z : Cube N) :
    (if word g (D.rMap (D.left ∘ s) x) (D.cMap (D.right ∘ s) y) = z
      then D.rowMask s x * D.colMask s y else 0) =
    ∑ k : N → T, D.poly s k z * (D.rows s k x * D.cols s k y) := by
  have p := congrArg (fun f : N → K => ∏ n, f n)
    (funext (fun n => D.identity (s n) (x n) (y n) (z n)))
  rw [all_or_zero
    (fun n => g (D.row (D.left (s n)) (x n)) (D.col (D.right (s n)) (y n)) = z n)
    (fun n => D.lm (s n) (x n) * D.rm (s n) (y n)), Fintype.prod_sum] at p
  simpa only [prod_mul_distrib, word, rMap, cMap, Function.comp_apply, funext_iff,
    rowMask, colMask, poly, rows, cols, tensor, rIx, cIx] using p

variable [Fintype X] [Fintype Y] [DecidableEq U] [DecidableEq V]
def leftWeight (s : N → S) (L : ((N → U) → K) →ₗ[K] K) :=
  push (D.rMap (D.left ∘ s)) (entry L * D.rowMask s)
def rightWeight (s : N → S) (P : ((N → V) → K) →ₗ[K] K) :=
  push (D.cMap (D.right ∘ s)) (entry P * D.colMask s)

def pairing (s : N → S) (L : ((N → U) → K) →ₗ[K] K)
    (P : ((N → V) → K) →ₗ[K] K)
    (u : (N → X) → K) (v : (N → Y) → K) (k : N → T) :=
  L (D.rows s k * (u ∘ D.rMap (D.left ∘ s))) * P (D.cols s k * (v ∘ D.cMap (D.right ∘ s)))

theorem expand (s : N → S) (L : ((N → U) → K) →ₗ[K] K)
    (P : ((N → V) → K) →ₗ[K] K)
    (u : (N → X) → K) (v : (N → Y) → K) (z : Cube N) :
    profile g (D.leftWeight s L) (D.rightWeight s P) (fun x y => u x * v y) z =
      ∑ k, D.pairing s L P u v k * D.poly s k z := by
  let F := D.rMap (D.left ∘ s)
  let G := D.cMap (D.right ∘ s)
  let f := fun x y (k : N → T) => D.poly s k z *
      ((entry L x * (D.rows s k x * u (F x))) * (entry P y * (D.cols s k y * v (G y))))
  unfold profile leftWeight rightWeight
  simp_rw [← mul_sum, push_sum]
  trans ∑ x, ∑ y, ∑ k, f x y k
  · apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    change (entry L x * D.rowMask s x) * ((entry P y * D.colMask s y) *
      (if word g (F x) (G y) = z then u (F x) * v (G y) else 0)) = _
    trans (if word g (F x) (G y) = z then D.rowMask s x * D.colMask s y else 0) *
      (entry L x * entry P y * (u (F x) * v (G y)))
    · split <;> ring
    · unfold F G
      rw [D.mask, sum_mul]
      apply sum_congr rfl
      intro k _
      unfold f F G
      ring
  · simp_rw [show ∀ x, (∑ y, ∑ k, f x y k) = ∑ k, ∑ y, f x y k from fun _ => sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    unfold pairing
    rw [← entry_sum L, ← entry_sum P]
    simp only [f,F,G,Function.comp_apply,Pi.mul_apply,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    ring

variable [Nonempty S] [Fintype A] [Fintype B] [Fintype I] [Fintype H]

/-- One choice of sample and normalized product weights expands the whole list.
Keeping the coefficients lets the selector count only output-dependent terms. -/
theorem expand_products (hl : 1 < l) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (u : J → (N → X) → K) (v : J → (N → Y) → K) :
    ∃ (s : N → S) (a : (N → X) → K) (b : (N → Y) → K) (c : J → (N → T) → K),
      (∀ z, profile g a b (fun _ _ => 1) z = 1) ∧
      (∀ j z, profile g a b (fun x y => u j x * v j y) z = ∑ k, c j k * D.poly s k z) ∧
      ∀ j k, c j k ≠ 0 → (w j)^2 * l ^ (support k).card ≤ (∑ j, w j)^2 := by
  obtain ⟨s,L,P,diag,off,bound⟩ := D.project hl w hw u v
  refine ⟨s,D.leftWeight s L,D.rightWeight s P,fun j => D.pairing s L P (u j) (v j),
    ?_,fun j => D.expand s L P (u j) (v j),bound⟩
  intro z
  have h := D.expand s L P (fun _ => 1) (fun _ => 1) z
  have hp (k : N → T) : D.pairing s L P (fun _ => 1) (fun _ => 1) k =
      L (D.rows s k) * P (D.cols s k) := by
    change L (D.rows s k * 1) * P (D.cols s k * 1) = _
    rw [mul_one, mul_one]
  rw [sum_eq_single (0 : N → T)] at h
  · simpa [hp, diag, poly, D.target] using h
  · intro k _ hk
    rw [hp, off k hk, zero_mul]
  · simp

end Scheme
end AlgebraicCycle
