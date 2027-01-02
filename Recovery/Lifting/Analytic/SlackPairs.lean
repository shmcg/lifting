import Lifting.Analytic.SlackModel
import Lifting.Analytic.SlackMoment

/-! The XOR restriction of the quadratic slack has eigenvalue two in every
Walsh direction on two letters. A perturbation of sup norm at most one
therefore keeps those directions independent. -/
noncomputable section
namespace CliquePSD
open Finset Balanced Balanced.Swap CliqueLP
open scoped BigOperators Classical

variable {n : ℕ}

abbrev Pairs2 (n : ℕ) := ↥(powersetCard 2 (univ : OddMid.Mask n))

lemma pair_card (n : ℕ) : Fintype.card (Pairs2 n) = n.choose 2 := by
  rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]

def quad (z : Word n) := OddMid.signs z ^ 2 - 1

lemma pair_product (i j : Fin n) (s : OddMid.Mask n) (hs : s.card = 2) :
    fourier (fun z => sgn (z i) * sgn (z j)) s =
      if ({i,j} : OddMid.Mask n) = s then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    have hn : ({i,i} : OddMid.Mask n) ≠ s := by
      intro e
      rw [← e] at hs
      simp at hs
    have hn' : (∅ : OddMid.Mask n) ≠ s := by intro e; rw [← e] at hs; simp at hs
    have h : (fun z : Word n => sgn (z i) * sgn (z i)) = chi ∅ := by
      funext z
      rw [sgn_square]; simp [chi]
    rw [h,Positive.orth,ite_eq_right hn,ite_eq_right hn']
  · have h : (fun z : Word n => sgn (z i) * sgn (z j)) = chi {i,j} := by
      funext z
      simp [chi,hij]
    rw [h,Positive.orth]

lemma pair_row (a b i : Fin n) (hab : a ≠ b) :
    (∑ j, if ({i,j} : OddMid.Mask n) = {a,b} then (1:ℝ) else 0) =
      (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
  by_cases ha : i = a
  · subst i
    rw [sum_eq_single_of_mem b (mem_univ b)]
    · simp [hab]
    · intro j _ hj
      rw [ite_eq_right]
      intro e
      have h : b ∈ ({a,j} : OddMid.Mask n) := by rw [e]; simp
      simp [Ne.symm hab,Ne.symm hj] at h
  by_cases hb : i = b
  · subst i
    rw [sum_eq_single_of_mem a (mem_univ a)]
    · simp [Ne.symm hab,pair_comm b a]
    · intro j _ hj
      rw [ite_eq_right]
      intro e
      have h : a ∈ ({b,j} : OddMid.Mask n) := by rw [e]; simp
      simp [hab,Ne.symm hj] at h
  rw [ite_eq_right ha,ite_eq_right hb,add_zero]
  refine sum_eq_zero fun j _ => ite_eq_right ?_
  intro e
  have h : i ∈ ({a,b} : OddMid.Mask n) := by rw [← e]; simp
  simp [ha,hb] at h

lemma pair_fourier (s : OddMid.Mask n) (hs : s.card = 2) : fourier quad s = 2 := by
  have h : fourier (fun _ => 1) s = 0 := by
    have hn : (∅ : OddMid.Mask n) ≠ s := by intro e; rw [← e] at hs; simp at hs
    simpa [show (chi (∅ : OddMid.Mask n)) = (fun _ => 1) by funext; simp [chi],hn]
      using Positive.orth ∅ s
  have e : fourier quad s =
      (∑ i, ∑ j, fourier (fun z => sgn (z i) * sgn (z j)) s) - fourier (fun _ => 1) s := by
    simp only [quad,OddMid.signs,fourier,sq,sum_mul,mul_sum,expect_sum_comm,sub_mul,expect_sub_distrib]
    rw [sum_comm]
  rw [e,h,sub_zero]
  simp only [pair_product _ _ s hs]
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hs
  simp [pair_row _ _ _ hab,sum_add_distrib]
  norm_num

def series (a : Pairs2 n → ℝ) (z : Word n) : ℝ := ∑ t, a t * chi t.val z

lemma series_coeff (a : Pairs2 n → ℝ) (t : Pairs2 n) : fourier (series a) t.val = a t := by
  have e : fourier (series a) t.val = ∑ s, a s * fourier (chi s.val) t.val := by
    simp only [series,fourier,sum_mul,mul_assoc,expect_sum_comm,mul_expect]
  rw [e]
  simp [Positive.orth]

lemma series_eigen (a : Pairs2 n → ℝ) (x : Word n) :
    (𝔼 y, quad (shift y x) * series a y) = 2 * series a x := by
  calc
    _ = ∑ t, a t * fourier (fun y => quad (shift y x)) t.val := by
      simp only [series, fourier,mul_sum,expect_sum_comm,mul_left_comm (quad _) (a _),
        ← mul_expect]
    _ = _ := by
      simp only [fourier_shift,series,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [pair_fourier _ (mem_powersetCard.mp i.property).2]
      ring

lemma independent (a : Pairs2 n → ℝ) (T : Word n → Word n → ℝ)
    (ht : ∀ x y, |T x y - quad (shift y x)| ≤ 1)
    (h : ∀ x, (𝔼 y, T x y * series a y) = 0) : ∀ t, a t = 0 := by
  have h₀ (x : Word n) : 2 * |series a x| ≤ 𝔼 y, |series a y| := by
    calc
      _ = |𝔼 y, (T x y - quad (shift y x)) * series a y| := by
        simp only [sub_mul,expect_sub_distrib,h,zero_sub,abs_neg,series_eigen,abs_mul]
        norm_num
      _ ≤ _ := by
        apply (abs_expect_le _ _).trans
        refine expect_le_expect fun y _ => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (ht x y)
  have hi := expect_le_expect (s:=univ) (fun x _ => h₀ x)
  rw [← mul_expect,Fintype.expect_const] at hi
  have hz : series a = 0 := by
    funext x
    change series a x = 0
    exact abs_nonpos_iff.mp (by linarith [h₀ x])
  intro t
  rw [← series_coeff a t,hz]
  simp [fourier]

end CliquePSD
