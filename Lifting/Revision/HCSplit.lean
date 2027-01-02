import Lifting.Revision.HCNorm

noncomputable section
namespace BaseLimit
open Finset Real Arbitrary Arbitrary.Nec Balanced.Positive
open scoped BigOperators Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
  {p q : ℝ} {G : Gadget X Y} {n : ℕ}

/-! Control large positive deviations in Lᵖ, and bounded signed deviations in L².
The constants depend on p alone, even when the probability spaces are large. -/

namespace UnitCost

def tailAt (T x : ℝ) := if T < x then x-1 else 0

lemma tail_range {T x : ℝ} (hT : 1 ≤ T) (hx : 0 ≤ x) :
    0 ≤ tailAt T x ∧ tailAt T x ≤ x := by
  unfold tailAt
  split <;> constructor <;> linarith

lemma truncation (hp : 1 < p) (hp2 : p ≤ 2) :
    ∃ T L : ℝ, 1 ≤ T ∧ 0 < L ∧ ∀ x : ℝ, 0 ≤ x →
    (tailAt T x)^p ≤ 2 * (x^p - 1 - p*(x-1)) ∧
    p * (x - 1 - tailAt T x)^2 ≤ L*2 * (x^p - 1 - p*(x-1)) := by
  have hp0 := zero_lt_one.trans hp
  have ht := sub_pos.mpr hp
  let T := (2*p)^(1/(p-1))
  have hT : 1 ≤ T := Real.one_le_rpow (by linarith) (by positivity)
  have hpow : T^(p-1) = 2*p := by
    rw [show T = (2*p)^(1/(p-1)) from rfl,← Real.rpow_mul (by positivity : 0 ≤ 2*p),
      one_div_mul_cancel ht.ne',Real.rpow_one]
  let L := (2-1) * T^(2-p)/(p-1)
  have hl : 0 < L := by have h := zero_lt_one.trans_le hT; unfold L; positivity
  refine ⟨T,L,hT,hl,fun x hx => ?_⟩
  have hd : 0 ≤ x^p-1-p*(x-1) := by linarith only [bernoulli hx hp.le]
  unfold tailAt
  split
  · next h =>
    have hx1 := hT.trans_lt h
    have hb : 2*p*x ≤ x^p := by
      calc
        _ ≤ x^(p-1)*x := mul_le_mul_of_nonneg_right (hpow.symm.trans_le
          (Real.rpow_le_rpow (zero_le_one.trans hT) h.le ht.le)) hx
        _ = _ := by rw [← Real.rpow_add_one (zero_lt_one.trans hx1).ne',sub_add_cancel]
    constructor
    · apply le_trans (Real.rpow_le_rpow (sub_nonneg.mpr hx1.le)
        (sub_le_self x zero_le_one) hp0.le)
      linarith
    · rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact mul_nonneg (by positivity) hd
  · next h =>
    rw [Real.zero_rpow hp0.ne',sub_zero]
    have hd' := deficit hp hp2 hT (L := L) (by
      unfold L
      rw [div_mul_cancel₀ _ ht.ne']) hx (le_of_not_gt h)
    rw [Real.rpow_two] at hd'
    exact ⟨mul_nonneg (by norm_num) hd,by linarith only [hd']⟩

variable [Nonempty X]

lemma mean_nonneg_gap {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hp : 1 < p)
    (he : normp p f = 1) : 0 ≤ 1 - 𝔼 x, f x := by
  simpa only [abs_of_nonneg (hf _), sub_nonneg] using np_mean f hp.le he

/-- An alphabet-independent constant works simultaneously on both word spaces. -/
theorem split_sq (hp : 1 < p) (hp2 : p ≤ 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ {Z : Type} [Fintype Z] [Nonempty Z] (f : Z → ℝ),
      (∀ x, 0 ≤ f x) → normp p f = 1 →
      ∃ a b : Z → ℝ, (∀ x, 0 ≤ a x) ∧ (∀ x, f x = 1 + a x + b x) ∧
        normp p a ^ 2 ≤ A*(1 - 𝔼 x, f x) ∧ normp 2 b ^ 2 ≤ A*(1 - 𝔼 x, f x) := by
  obtain ⟨T,L,hT,hL,h⟩ := truncation hp hp2
  have hp0 := zero_lt_one.trans hp
  refine ⟨2*p+2*L,by positivity,?_⟩
  intro Z _ _ f hf he
  let a := fun x => tailAt T (f x)
  let b := fun x => f x - 1 - a x
  have ha (x) : 0 ≤ a x := (tail_range hT (hf x)).1
  have hsmall : normp p a ≤ 1 := by
    rw [← he,← Real.rpow_le_rpow_iff (np_nn _ _) (np_nn _ _) hp0,norm_rpow ha hp0,norm_rpow hf hp0]
    exact expect_le_expect fun x _ => Real.rpow_le_rpow (ha x) (tail_range hT (hf x)).2 hp0.le
  have hn := mean_nonneg_gap hf hp he
  refine ⟨a,b,ha,fun x => by unfold b; ring,?_,?_⟩
  · have hu := expect_le_expect (s := univ) (fun x _ => (h _ (hf x)).1)
    simp only [← mul_expect,expect_sub_distrib,Fintype.expect_const,
      ← norm_rpow hf hp0,he,Real.one_rpow] at hu
    rw [← Real.rpow_two]
    apply le_trans (Real.rpow_le_rpow_of_exponent_ge_of_imp (np_nn _ _) hsmall hp2
      (by intros; norm_num at *))
    rw [norm_rpow ha hp0]
    unfold a
    linarith only [hu,mul_nonneg hL.le hn]
  · have hu := expect_le_expect (s := univ) (fun x _ => (h _ (hf x)).2)
    simp only [← mul_expect,expect_sub_distrib,Fintype.expect_const,
      ← norm_rpow hf hp0,he,Real.one_rpow] at hu
    rw [np_sq]
    unfold b a
    apply le_of_mul_le_mul_left _ hp0
    linarith only [hu,mul_nonneg (sq_nonneg p) hn]

end UnitCost
end BaseLimit
