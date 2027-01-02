import Lifting.Strengthening.Uniform
import Lifting.Arbitrary.NecLaw

/-! For a nonconstant row marginal, a likelihood-ratio event distinguishes the
two perturbations of the midpoint at distance Θ(n^(-1/2)).  The proof quantifies
the affinity argument from Arbitrary.NecProduct. -/
noncomputable section
namespace Arbitrary.Uniform
open Finset Filter
open scoped BigOperators
open Arbitrary.Nec
variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

lemma decay {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (n : ℕ) :
    (1 + n*(1-r)) * r^n ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (one_add_mul_le_pow (a := 1-r) (by linarith) n) (pow_nonneg hr _)) ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by linarith) hr) (by nlinarith [sq_nonneg (1-r)])

private lemma affinity_aux {p q r s h : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (he : r+s = p+q) (hd : r-s = 2*h*(p-q)) :
    (p-q)^2 / (p+q) * h^2 ≤ (r+s)/2 - √r * √s := by
  have h₁ : 0 ≤ (r+s)/2 - √r * √s := by
    nlinarith only [sq_nonneg (√r - √s), Real.sq_sqrt hr, Real.sq_sqrt hs]
  by_cases hzero : p+q = 0
  · simpa only [hzero, div_zero, zero_mul] using h₁
  have h₂ : (r+s)/2 + √r * √s ≤ p+q := by linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ (lt_of_le_of_ne (add_nonneg hp hq) (Ne.symm hzero))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ h₁)
  have ht : (√r*√s)^2 = r*s := by rw [mul_pow, Real.sq_sqrt hr, Real.sq_sqrt hs]
  linarith only [ht, congrArg (fun x : ℝ => x^2) hd]

private lemma separation {P Q : X → ℝ} (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (hne : P ≠ Q) : 0 < 𝔼 x, (P x - Q x)^2 / (P x + Q x) := by
  have hn (x) : 0 ≤ (P x - Q x)^2 / (P x + Q x) :=
    div_nonneg (sq_nonneg _) (add_nonneg (hp x) (hq x))
  refine lt_of_le_of_ne (expect_nonneg fun x _ => hn x) ?_
  intro h
  apply hne
  funext x
  have hx := (expect_eq_zero_iff_of_nonneg (fun x _ => hn x)).mp h.symm x (mem_univ x)
  rcases div_eq_zero_iff.mp hx with hs|hs
  · nlinarith only [hs]
  · linarith only [hs, hp x, hq x]

private lemma product_test {R S : X → ℝ} (hr : ∀ x, 0 ≤ R x) (hs : ∀ x, 0 ≤ S x)
    (hs₁ : (𝔼 x, S x) = 1)
    (ha : (𝔼 x, √(R x) * √(S x))^n ≤ 1/16) :
    ∃ u : (Fin n → X) → ℝ, (∀ x, u x = 0 ∨ u x = 1) ∧
      (𝔼 x, u x * ∏ i, R (x i)) ≤ 1/16 ∧ 15/16 ≤ (𝔼 x, u x * ∏ i, S (x i)) := by
  let r := fun x : Fin n → X => ∏ i, R (x i)
  let s := fun x : Fin n → X => ∏ i, S (x i)
  let u := fun x => if r x ≤ s x then (1:ℝ) else 0
  have hc : (𝔼 x, s x) = 1 := by
    unfold s
    rw [Balanced.Signed.tensorMean (fun _ => S)]
    simp [hs₁]
  have hb : (𝔼 x, √(r x) * √(s x)) ≤ 1/16 := by
    have ht (x : Fin n → X) :
        √(r x) * √(s x) = ∏ i, √(R (x i)) * √(S (x i)) := by
      unfold r s
      rw [Real.sqrt_prod _ (fun i _ => hr (x i)), Real.sqrt_prod _ (fun i _ => hs (x i)),
        prod_mul_distrib]
    simp_rw [ht]
    rw [Balanced.Signed.tensorMean (fun _ x => √(R x) * √(S x))]
    simpa using ha
  refine ⟨u, fun x => by unfold u; split <;> simp, ?_, ?_⟩
  · refine le_trans (expect_le_expect fun x _ => ?_) hb
    have h₁ : 0 ≤ r x := prod_nonneg fun i _ => hr (x i)
    change u x * r x ≤ _
    unfold u
    split
    · rename_i h
      nlinarith only [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg (r x)),
        Real.mul_self_sqrt h₁]
    · rw [zero_mul]; positivity
  · have hc' : (𝔼 x, (s x - u x * s x)) ≤ 1/16 := by
      refine le_trans (expect_le_expect fun x _ => ?_) hb
      have h₁ : 0 ≤ s x := prod_nonneg fun i _ => hs (x i)
      unfold u
      split
      · rw [one_mul,sub_self]; positivity
      · rename_i h
        nlinarith only [mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (le_of_not_ge h))
          (Real.sqrt_nonneg (s x)), Real.mul_self_sqrt h₁]
    rw [expect_sub_distrib, hc] at hc'
    change 15/16 ≤ (𝔼 x, u x * s x)
    linarith

private lemma marginal (G : Gadget X Y) (b : Bool) (t : ℝ) (u : (Fin n → X) → ℝ) :
    noiseAt b t (profile G (fun x _ => u x)) =
      (𝔼 x, u x * ∏ i, 𝔼 y, mix G b t (x i) y) := by
  have h := test_noise G b t u (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  unfold test
  refine expect_congr rfl fun z _ => ?_
  simp only [mul_one, ← mul_expect, Balanced.Signed.tensorMean (fun i a => mix G b t (z i) a)]

theorem unequal (G : Gadget X Y) (b : Bool)
    (hne : (fun x => 𝔼 y, G.dens b x y) ≠ fun x => 𝔼 y, G.dens (!b) x y) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in Filter.atTop, ∃ (h : ℝ) (u : (Fin n → X) → ℝ),
      0 < h ∧ h ≤ 1/16 ∧ (n:ℝ)*h^2 ≤ A ∧ (∀ x, u x = 0 ∨ u x = 1) ∧
      noiseAt b (1/2-h) (profile G (fun x _ => u x)) ≤ 1/16 ∧
      15/16 ≤ noiseAt b (1/2+h) (profile G (fun x _ => u x)) := by
  let P x := 𝔼 y, G.dens b x y
  let Q x := 𝔼 y, G.dens (!b) x y
  let δ := 𝔼 x, (P x - Q x)^2 / (P x + Q x)
  have hp (x) : 0 ≤ P x := expect_nonneg fun y _ => G.dens_nonneg _ _ _
  have hq (x) : 0 ≤ Q x := expect_nonneg fun y _ => G.dens_nonneg _ _ _
  have hd : 0 < δ := separation hp hq hne
  let A := 16 / δ
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,hA,?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (256*A)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : 256*A < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hn₀ : 0 < (n:ℝ) := by linarith
  let h := √(A/n)
  have hh : 0 < h := by unfold h; positivity
  have hscale : n*h^2 = A := by
    unfold h
    rw [Real.sq_sqrt (by positivity)]
    exact mul_div_cancel₀ _ hn₀.ne'
  have hh' : h ≤ 1/16 := by
    have he : h^2 < 1/256 := (mul_lt_mul_iff_right₀ hn₀).mp (by linarith)
    nlinarith
  let R x := 𝔼 y, mix G b (1/2-h) x y
  let S x := 𝔼 y, mix G b (1/2+h) x y
  have hr (x) : 0 ≤ R x := expect_nonneg fun y _ =>
    (mix_pos G b (t := 1/2-h) (by linarith) (by linarith) x y).le
  have hs (x) : 0 ≤ S x := expect_nonneg fun y _ =>
    (mix_pos G b (t := 1/2+h) (by linarith) (by linarith) x y).le
  have hr₁ : (𝔼 x, R x) = 1 := mix_mean G b _
  have hs₁ : (𝔼 x, S x) = 1 := mix_mean G b _
  let r := 𝔼 x, √(R x) * √(S x)
  have hr₀ : 0 ≤ r := expect_nonneg fun x _ => by positivity
  have he : δ*h^2 ≤ 1-r := by
    have hm : (𝔼 x, (R x+S x)/2) = 1 := by
      rw [← expect_div,expect_add_distrib, hr₁, hs₁]; norm_num
    unfold δ r
    rw [expect_mul, ← hm, ← expect_sub_distrib]
    refine expect_le_expect fun x _ => affinity_aux (hp x) (hq x) (hr x) (hs x) ?_ ?_ <;>
      simp only [P,Q,R,S,mix,expect_add_distrib,← mul_expect] <;> ring
  have hd' : 16 ≤ n*(1-r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he hn₀.le)
    rw [mul_left_comm, hscale]
    exact (mul_div_cancel₀ (16:ℝ) hd.ne').symm.le
  have hsml : r^n ≤ 1/16 := by
    have h₁ : r ≤ 1 := by nlinarith [show 0 ≤ δ*h^2 by positivity]
    have h₂ := decay hr₀ h₁ n
    linarith only [h₂,mul_le_mul_of_nonneg_right hd' (pow_nonneg hr₀ n),pow_nonneg hr₀ n]
  obtain ⟨u,hu,hl,hg⟩ := product_test hr hs hs₁ hsml
  refine ⟨h,u,hh,hh',hscale.le,hu,?_,?_⟩
  · rw [marginal]; exact hl
  · rw [marginal]; exact hg

end Arbitrary.Uniform
