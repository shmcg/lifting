import Lifting.Analytic.Query

/-! Sampling from arbitrary exact positive expansions. On a failed test we
read the input and sample from the residual law. No failure occurs at z. -/
noncomputable section
namespace Pointwise
open Balanced (Word)
open Balanced.Positive Finset Real
open scoped BigOperators Classical
variable {n : ℕ} {A : Type} [Fintype A]

def meanReads (c : A → Pattern n → ℝ) (z : Word n) : ℝ :=
  ∑ a, ∑ s, (width s : ℝ) * (c a s * cube s z)

private lemma residual (p a : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (ha : ∀ i, a i ≤ p i) :
    ∃ r : A → ℝ, (∀ i, 0 ≤ r i) ∧ ∑ i, r i = 1 ∧
      ∀ i, a i + (1 - ∑ j, a j) * r i = p i := by
  have hsum : ∑ i, (p i - a i) = 1 - ∑ i, a i := by rw [sum_sub_distrib,hm]
  by_cases h : 1 - ∑ i, a i = 0
  · refine ⟨p,hp,hm,fun i => ?_⟩
    have e := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun j => p j - a j)
      (fun j _ => sub_nonneg.mpr (ha j))).mp (hsum.trans h) i (mem_univ i)
    rw [h,zero_mul,add_zero]
    exact (sub_eq_zero.mp e).symm
  · refine ⟨fun i => (p i - a i)/(1 - ∑ j, a j),fun i => div_nonneg
      (sub_nonneg.mpr (ha i)) (hsum ▸ sum_nonneg (fun j _ => sub_nonneg.mpr (ha j))),?_,?_⟩
    · rw [← sum_div,hsum,div_self h]
    · intro i; rw [mul_div_cancel₀ _ h]; ring

theorem exact_sampler (z : Word n) (F : Word n → A → ℝ) (c : A → Pattern n → ℝ)
    (hc : ∀ a s, 0 ≤ c a s) (he : ∀ w a, F w a = ∑ s, c a s * cube s w)
    (hm : ∀ w, ∑ a, F w a = 1) :
    Reads z A F (meanReads c z) := by
  let p := fun i : A × Pattern n => c i.1 i.2 * cube i.2 z
  have hp (i) : 0 ≤ p i := mul_nonneg (hc _ _) (cube_pos _ _)
  have hsum : ∑ i, p i = 1 := by
    rw [Fintype.sum_prod_type,← hm z]
    exact sum_congr rfl fun a _ => (he z a).symm
  let t := fun w a => ∑ s, p (a,s) * cube s w
  have ht (w a) : t w a ≤ F w a := by
    rw [he]
    refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ?_ (cube_pos _ _)
    simp only [p]
    rcases cube_bit s z with e|e <;> simp [e,hc a s]
  have hf (w a) : 0 ≤ F w a :=
    le_trans (sum_nonneg (fun s _ => mul_nonneg (hp (a,s)) (cube_pos _ _))) (ht w a)
  choose R hr hr' eq using fun w => residual (F w) (t w) (hf w) (hm w) (ht w)
  have hR := Reads.full z R hr hr'
  let D := fun (i : A × Pattern n) w a =>
    cube i.2 w * atom i.1 a + (1 - cube i.2 w) * R w a
  have hD (i : A × Pattern n) : ∃ d : Word n → A → ℝ, Reads z A d (width i.2) ∧
      ∀ w a, p i * d w a = p i * D i w a := by
    by_cases h : cube i.2 z = 1
    · refine ⟨_, Reads.test i.2 h i.1 hR, fun w a => ?_⟩
      rcases cube_bit i.2 w with e|e <;> simp [D,e]
    · have hh := Reads.inspect (support i.2) (fun _ _ => atom i.1) (fun _ => 0)
        (fun _ => Reads.leaf (z := z) i.1) z
      refine ⟨_, by simpa [support_card] using hh, fun w a => ?_⟩
      have e := (cube_bit i.2 z).resolve_right h
      simp [p,e]
  choose d hd hde using hD
  have H := Reads.draw p hp hsum d (fun i => width i.2) hd
  have first (w a) : ∑ i, p i * cube i.2 w * atom i.1 a = t w a := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp [atom,t]
  have second (w) : ∑ i, p i * (1-cube i.2 w) = 1 - ∑ a, t w a := by
    simp only [mul_sub,mul_one,sum_sub_distrib,hsum]
    rw [Fintype.sum_prod_type]
  convert H using 1
  · funext w a
    simp_rw [hde,D,mul_add,← mul_assoc,sum_add_distrib,first,← sum_mul,second]
    exact (eq w a).symm
  · rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => sum_congr rfl fun s _ => mul_comm _ _

end Pointwise
