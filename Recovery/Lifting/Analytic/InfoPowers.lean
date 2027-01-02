import Lifting.Analytic.InfoMarginal

/-! Exact tensorization of information, before any bound on types. -/
noncomputable section
namespace Pointwise
open Balanced (Word)
open Balanced.Positive Arbitrary Real Finset
open scoped Classical BigOperators
variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ}

private lemma score_one (f g : X → ℝ) (i : Fin k) :
    (𝔼 x : Fin k → X, (∏ j, f (x j)) * g (x i)) =
      (𝔼 x, f x)^(k-1) * 𝔼 x, f x * g x := by
  let h := fun j x => f x * (if i = j then g x else 1)
  have hs : ∀ x : Fin k → X, (∏ j, f (x j)) * g (x i) = ∏ j, h j (x j) := by
    intro x
    simp only [h,prod_mul_distrib]
    rw [prod_ite_eq _ _ (fun j => g (x j)),ite_eq_left (mem_univ _)]
  simp_rw [hs]
  rw [Balanced.Signed.tensorMean h, ← mul_prod_erase _ _ (mem_univ i)]
  have h₁ : (∏ j ∈ univ.erase i, 𝔼 x, h j x) = (𝔼 x, f x)^(k-1) := by
    have h₂ : (∏ j ∈ univ.erase i, 𝔼 x, h j x) = ∏ _j ∈ univ.erase i, 𝔼 x, f x := by
      refine prod_congr rfl fun j hj => ?_
      simp [h, Ne.symm (mem_erase.mp hj).1]
    rw [h₂, prod_const, card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  rw [h₁,mul_comm]
  simp [h]

private lemma score (k : ℕ) (f g : (Fin n → X) → ℝ) (h : ∀ x, g x = 0 → f x = 0) :
    (𝔼 x, copies k f x * log (copies k g x)) =
      (k : ℝ) * (𝔼 x, f x)^(k-1) * 𝔼 x, f x * log (g x) := by
  have ht (x : Fin k → Fin n → X) :
      (∏ i, f (x i)) * log (∏ i, g (x i)) = (∏ i, f (x i)) * ∑ i, log (g (x i)) := by
    by_cases hb : ∀ i, g (x i) ≠ 0
    · rw [Real.log_prod (fun i _ => hb i)]
    push Not at hb
    obtain ⟨i,hi⟩ := hb
    rw [prod_eq_zero (mem_univ i) (h _ hi),zero_mul,zero_mul]
  apply Eq.trans (b := 𝔼 x : Fin k → Fin n → X, (∏ i, f (x i)) * ∑ i, log (g (x i)))
  · exact Fintype.expect_equiv (blocks k n X) _ _ fun x => ht _
  simp only [mul_sum,expect_sum_comm,score_one f (fun x => log (g x)),sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

lemma powers (G : Gadget X Y) (z : Word n) (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ)
    (k : ℕ) :
    internal G (repeatWord k z) (fun x y => copies k u x * copies k v y) =
      (k:ℝ) * (profile G (fun x y => u x * v y) z)^(k-1) * internal G z (fun x y => u x * v y) := by
  let M := fun x y => u x * v y
  let A := fun (x : Fin (k*n) → X) (y : Fin (k*n) → Y) =>
    ∏ i, M (blocks k n X x i) (blocks k n Y y i)
  have hA : (fun x y => copies k u x * copies k v y) = A := by
    funext x y
    simp [A, M, copies,prod_mul_distrib]
  have hu (x : Fin n → X) (h : u x = 0) : rowMass G z M x = 0 := by simp [rowMass,M,h]
  have hv (y : Fin n → Y) (h : v y = 0) : colMass G z M y = 0 := by simp [colMass,M,h]
  rw [hA,internal_factor _ _ A (copies k u) (copies k v) (congrFun₂ hA.symm),
    internal_factor _ _ _ u v (fun _ _ => rfl)]
  unfold A
  simp only [rowPower, colPower, score k _ u hu, score k _ v hv,
    score k (rowMass G z M) _ (fun _ h => h),score k (colMass G z M) _ (fun _ h => h),
    row_sum, col_sum]
  unfold M
  ring

end Pointwise
