import Lifting.Strengthening.UniformGap
import Lifting.Arbitrary.Necessary

/-! A disconnected color gives a common sign. Taking the rectangle on which
both coordinate products are positive gives an exact factored profile and
a jump at distance Θ(1/n) from that color. -/
noncomputable section
namespace Arbitrary.Uniform
open Finset Filter
open scoped BigOperators
open Arbitrary.Nec
open Balanced (Word sgn)
variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

private lemma signs (G : Gadget X Y) (b : Bool) (hc : ¬ Connected G b) :
    ∃ (u : X → ℝ) (v : Y → ℝ) (p : ℝ),
    (∀ x, (u x)^2 = 1) ∧ (∀ y, (v y)^2 = 1) ∧ 0 < p ∧ p ≤ 1 ∧
    ∀ a, corr (G.dens a) u v = 1-p+p*sgn b*sgn a := by
  unfold Connected at hc
  push Not at hc
  obtain ⟨f,g,he,x,y,hne⟩ := hc
  let u := fun z => if f z = f x then (1:ℝ) else -1
  let v := fun w => if g w = f x then (1:ℝ) else -1
  have hu : ∀ z, (u z)^2 = 1 := by intro z; unfold u; split <;> norm_num
  have hv : ∀ w, (v w)^2 = 1 := by intro w; unfold v; split <;> norm_num
  have hb : corr (G.dens b) u v = 1 := by
    refine Eq.trans ?_ (G.dens_mean b)
    refine expect_congr rfl fun z _ => expect_congr rfl fun w _ => ?_
    by_cases hz : G.g z w = b
    · have hw : u z = v w := by simp only [u, v, he z w hz]
      rw [hw, ← sq, hv, one_mul]
    · simp only [Gadget.dens, Gadget.edge, ite_eq_right hz, zero_div, mul_zero]
  have hxy : G.g x y = !b := by
    have ht : G.g x y ≠ b := fun he' => hne (he x y he')
    cases b <;> cases h : G.g x y <;> simp_all only [Bool.not_false, Bool.not_true, ne_eq,
      not_true_eq_false]
  have hp : 0 < G.dens (!b) x y := by
    rw [Gadget.dens, Gadget.edge, ite_eq_left hxy]
    exact div_pos one_pos (G.freq_pos _)
  let r := corr (G.dens (!b)) u v
  have hr : r < 1 := by
    have ha (z w) : u z * v w * G.dens (!b) z w ≤ G.dens (!b) z w := by
      apply mul_le_of_le_one_left (G.dens_nonneg _ _ _)
      nlinarith only [sq_nonneg (u z - v w),hu z,hv w]
    have hs : u x * v y * G.dens (!b) x y < G.dens (!b) x y := by
      apply mul_lt_of_lt_one_left hp
      norm_num [u,v,Ne.symm hne]
    unfold r corr
    rw [← G.dens_mean (!b)]
    refine expect_lt_expect (fun z _ => expect_le_expect fun w _ => ha z w) ?_
    exact ⟨x,mem_univ _,expect_lt_expect (fun w _ => ha x w) ⟨y, mem_univ _, hs⟩⟩
  have hr' : -1 ≤ r := by
    have h1 : -1 = 𝔼 z, 𝔼 w, -1 * G.dens (!b) z w := by
      simp only [← mul_expect, G.dens_mean, mul_one]
    unfold r corr
    rw [h1]
    refine expect_le_expect fun z _ => expect_le_expect fun w _ => ?_
    apply mul_le_mul_of_nonneg_right _ (G.dens_nonneg _ _ _)
    nlinarith only [sq_nonneg (u z + v w),hu z,hv w]
  refine ⟨u,v,(1-r)/2,hu,hv,by linarith,by linarith,?_⟩
  intro a
  have hcases : a = b ∨ a = !b := by cases a <;> cases b <;> simp
  rcases hcases with rfl|rfl
  · rw [hb]
    cases a <;> norm_num [sgn]
  · change r = _
    cases b <;> norm_num [sgn] <;> ring

private lemma profile_par (G : Gadget X Y) (u : X → ℝ) (v : Y → ℝ) (z : Word n) :
    profile G (fun x y => par u x * par v y) z = ∏ i, corr (G.dens (z i)) u v := by
  unfold profile par corr
  simp only [← prod_mul_distrib]
  have hy (x : Fin n → X) :
      (𝔼 y : Fin n → Y, ∏ i, u (x i) * v (y i) * G.dens (z i) (x i) (y i)) =
        ∏ i, 𝔼 y, u (x i) * v y * G.dens (z i) (x i) y :=
    Balanced.Signed.tensorMean (fun i b => u (x i) * v b * G.dens (z i) (x i) b)
  simp_rw [hy]
  exact Balanced.Signed.tensorMean (fun i a => 𝔼 y, u a * v y * G.dens (z i) a y)

private def pos {α : Type} (u : α → ℝ) (x : Fin n → α) := (1 + par u x)/2

private lemma boolean {α : Type} (u : α → ℝ) (hu : ∀ x, (u x)^2 = 1) (x : Fin n → α) :
    pos u x = 0 ∨ pos u x = 1 := by
  rcases sq_eq_one_iff.mp (par_sign u hu x) with h|h <;> norm_num [pos,h]

private lemma expansion (G : Gadget X Y) [Regular G] (u : X → ℝ) (v : Y → ℝ) (z : Word n) :
    profile G (fun x y => pos u x * pos v y) z =
    (1 + (𝔼 x, u x)^n + (𝔼 y, v y)^n)/4 + (∏ i, corr (G.dens (z i)) u v)/4 := by
  let e : X → ℝ := fun _ => 1
  let f : Y → ℝ := fun _ => 1
  have hc (a : Bool) : corr (G.dens a) e f = 1 := by
    simp only [corr, e, f, one_mul, G.dens_mean]
  have hu (a : Bool) : corr (G.dens a) u f = 𝔼 x, u x := by
    simp only [corr, f, mul_one, ← mul_expect, G.row]
  have hv (a : Bool) : corr (G.dens a) e v = 𝔼 y, v y := by
    unfold corr
    rw [expect_comm]
    simp only [e,one_mul, ← mul_expect, G.col, mul_one]
  have H : profile G (fun x y => pos u x * pos v y) z =
      (profile G (fun x y => par e x * par f y) z +
        profile G (fun x y => par u x * par f y) z +
        profile G (fun x y => par e x * par v y) z +
        profile G (fun x y => par u x * par v y) z) / 4 := by
    simp only [profile, ← expect_add_distrib, expect_div]
    refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
    simp only [pos, par, e, f, prod_const_one]
    ring
  rw [H]
  simp only [profile_par,hc,hu,hv,prod_const_one,prod_const,card_univ,Fintype.card_fin]
  ring

private lemma noise_expansion (b : Bool) (p a t : ℝ) {f : Word n → ℝ}
    (hf : ∀ z, f z = a + (∏ i, (1-p+p*sgn b*sgn (z i)))/4) :
    noiseAt b t f = a + (1-2*p*t)^n/4 := by
  let w (c : Bool) := if c = b then 2*(1-t) else 2*t
  let j (c : Bool) := 1-p+p*sgn b*sgn c
  have h₁ : (𝔼 c, w c) = 1 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
    cases b <;> norm_num [w] <;> ring
  have h₂ : (𝔼 c, j c * w c) = 1-2*p*t := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
    cases b <;> norm_num [j,w,sgn] <;> ring
  have h₃ : (𝔼 z : Word n, ∏ i, w (z i)) = 1 := by
    rw [Balanced.Signed.tensorMean (fun _ => w)]
    simp only [h₁,prod_const_one]
  have h₄ : (𝔼 z : Word n, ∏ i, j (z i) * w (z i)) = (1-2*p*t)^n := by
    rw [Balanced.Signed.tensorMean (fun _ c => j c * w c)]
    simp only [h₂,prod_const,card_univ,Fintype.card_fin]
  change (𝔼 z, f z * ∏ i, w (z i)) = _
  conv_rhs => rw [← h₄, ← mul_one a, ← h₃]
  rw [mul_expect, expect_div, ← expect_add_distrib]
  refine expect_congr rfl fun z _ => ?_
  rw [hf,prod_mul_distrib]
  unfold j
  ring

theorem disconnected (G : Gadget X Y) [Regular G] (b : Bool) (hc : ¬ Connected G b) :
    ∃ (C p : ℝ), 0 < C ∧ 0 < p ∧ p ≤ 1 ∧
    ∀ᶠ n : ℕ in Filter.atTop, ∃ (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ) (a : ℝ),
    (∀ x, u x = 0 ∨ u x = 1) ∧ (∀ y, v y = 0 ∨ v y = 1) ∧
    Hard C (profile G (fun x y => u x * v y)) ∧
    ∀ z, profile G (fun x y => u x * v y) z = a + (∏ i, (1-p+p*sgn b*sgn (z i)))/4 := by
  obtain ⟨u,v,p,hu,hv,hp,hp₁,he⟩ := signs G b hc
  let A := 1/p
  have hA : 0 < A := by unfold A; positivity
  refine ⟨10000000*A,p,by positivity,hp,hp₁,?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (2+A)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : 2+A < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hn₀ : 0 < (n:ℝ) := by linarith
  let h := A/n
  have hh : 0 < h := by unfold h; positivity
  have hh' : h ≤ 1 := (div_le_iff₀ hn₀).mpr (by linarith)
  have hscale : n*h = A := mul_div_cancel₀ _ hn₀.ne'
  have hm : n*(p*h) = 1 := by
    rw [mul_left_comm,hscale]
    exact mul_div_cancel₀ _ hp.ne'
  have hz : 0 ≤ 1-2*p*h := by
    apply (mul_le_mul_iff_right₀ hn₀).mp
    linarith only [hm,hn',hA]
  have hw : 1-2*p*h ≤ 1 := by nlinarith [mul_pos hp hh]
  have hsml : (1-2*p*h)^n ≤ 1/2 := by
    have hd := decay hz hw n
    rw [show 1+n*(1-(1-2*p*h))=3 by linarith only [hm]] at hd
    linarith only [hd]
  let a := (1 + (𝔼 x, u x)^n + (𝔼 y, v y)^n)/4
  let f := profile (n := n) G (fun x y => pos u x * pos v y)
  have hf (z : Word n) : f z = a + (∏ i, (1-p+p*sgn b*sgn (z i)))/4 := by
    simp only [f,a,expansion,he]
  refine ⟨pos u,pos v,a,boolean u hu,boolean v hv,?_,hf⟩
  apply endpoint b A hh hh' hscale.le (profile_abs G (boolean u hu) (boolean v hv))
  change 1/8 ≤ noiseAt b 0 f - noiseAt b h f
  rw [noise_expansion b p a 0 hf,noise_expansion b p a h hf,mul_zero,sub_zero,one_pow]
  linarith only [hsml]

end Arbitrary.Uniform
