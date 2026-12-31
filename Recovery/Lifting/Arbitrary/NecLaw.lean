import Lifting.Arbitrary.NecDefs
import Lifting.Arbitrary.NecProduct

/-! Independent output flips give a product law. One-sided rectangle
tests force the row and column marginals of each color to be uniform. -/
noncomputable section
namespace Arbitrary.Nec
open Finset
open scoped BigOperators
variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

/-- The density of the one-letter pair conditional on a noisy output. -/
def mix (G : Gadget X Y) (b : Bool) (t : ℝ) (x : X) (y : Y) : ℝ :=
  (1-t) * G.dens b x y + t * G.dens (!b) x y

def test (D : X → Y → ℝ) (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ) : ℝ :=
  𝔼 x, 𝔼 y, u x * v y * ∏ i, D (x i) (y i)

def Close (P Q : X → Y → ℝ) : Prop :=
  ∀ (n : ℕ) (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ),
    (∀ x, u x = 0 ∨ u x = 1) → (∀ y, v y = 0 ∨ v y = 1) →
      |test P u v - test Q u v| ≤ 1/8

lemma test_noise (G : Gadget X Y) (b : Bool) (t : ℝ)
    (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ) :
    noiseAt b t (profile G (fun x y => u x * v y)) = test (mix G b t) u v := by
  unfold noiseAt profile test
  simp_rw [expect_mul]
  rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  simp only [mul_assoc, ← mul_expect, ← prod_mul_distrib]
  rw [Balanced.Signed.tensorMean
    (fun i a => G.dens a (x i) (y i) * (if a = b then 2*(1-t) else 2*t))]
  congr 2
  apply prod_congr rfl
  intro i _
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  cases b <;> norm_num [mix] <;> ring

theorem close_of_stable (G : Gadget X Y) (h : Stable G) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ b, Close (G.dens b) (mix G b t) := by
  obtain ⟨t,h1,h2,H⟩ := h
  refine ⟨t,h1,h2,?_⟩
  intro b n u v hu hv
  rw [← test_noise]
  exact H b n u v hu hv

lemma Close.flip {P Q : X → Y → ℝ} (h : Close P Q) :
    Close (fun y x => P x y) (fun y x => Q x y) := by
  intro n u v hu hv
  have he (D : X → Y → ℝ) : test (fun y x => D x y) u v = test D v u := by
    unfold test
    rw [expect_comm]
    refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
    rw [mul_comm (u y)]
  rw [he, he]
  exact h n v u hv hu

lemma mix_pos (G : Gadget X Y) (b : Bool) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (x : X) (y : Y) : 0 < mix G b t x y := by
  have h₀ := G.dens_nonneg b x y
  have h₁ := G.dens_nonneg (!b) x y
  unfold mix
  by_cases hx : G.g x y = b
  · have hp : 0 < G.dens b x y := by
      rw [Gadget.dens, Gadget.edge, ite_eq_left hx]
      exact div_pos one_pos (G.freq_pos b)
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') hp) (mul_nonneg ht.le h₁)
  · have hp : 0 < G.dens (!b) x y := by
      have hh : G.g x y = (!b) := by cases b <;> cases h : G.g x y <;> simp_all
      rw [Gadget.dens, Gadget.edge, ite_eq_left hh]
      exact div_pos one_pos (G.freq_pos _)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht'.le) h₀) (mul_pos ht hp)

lemma mix_mean (G : Gadget X Y) (b : Bool) (t : ℝ) :
    (𝔼 x, 𝔼 y, mix G b t x y) = 1 := by
  simp only [mix, expect_add_distrib, ← mul_expect, G.dens_mean]
  ring

private lemma close_marginal (G : Gadget X Y) (b : Bool) {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) (h : Close (G.dens b) (mix G b t)) (x : X) :
    (𝔼 y, G.dens b x y) = 𝔼 y, G.dens (!b) x y := by
  have eq : (fun x => 𝔼 y, G.dens b x y) = fun x => 𝔼 y, mix G b t x y := by
    apply marginal_eq _ _ (fun a => expect_nonneg fun c _ => G.dens_nonneg b a c)
      (fun a => expect_nonneg fun c _ => (mix_pos G b ht ht' a c).le)
      (G.dens_mean b) (mix_mean G b t)
    intro n u hu
    have hm (D : X → Y → ℝ) :
        test D u (fun _ => 1) = (𝔼 x, u x * ∏ i, 𝔼 y, D (x i) y) := by
      unfold test
      refine expect_congr rfl fun z _ => ?_
      simp only [mul_one, ← mul_expect, Balanced.Signed.tensorMean (fun i a => D (z i) a)]
    simpa only [hm] using h n u (fun _ => 1) hu (fun _ => Or.inr rfl)
  have hz := congrFun eq x
  simp only [mix, expect_add_distrib, ← mul_expect] at hz
  apply mul_left_cancel₀ ht.ne'
  linarith only [hz]

lemma freq_sum [Nonempty X] [Nonempty Y] (G : Gadget X Y) (b : Bool) :
    G.freq b + G.freq (!b) = 1 := by
  have he (x : X) (y : Y) : G.edge b x y + G.edge (!b) x y = 1 := by
    cases b <;> cases h : G.g x y <;> norm_num [Gadget.edge,h]
  simp only [Gadget.freq, ← expect_add_distrib, he, Fintype.expect_const]

theorem row_one [Nonempty X] [Nonempty Y] (G : Gadget X Y) (b : Bool) {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) (h : Close (G.dens b) (mix G b t)) (x : X) :
    (𝔼 y, G.dens b x y) = 1 := by
  have he (y : Y) : G.edge b x y + G.edge (!b) x y = 1 := by
    cases b <;> cases hh : G.g x y <;> norm_num [Gadget.edge,hh]
  have hw (z : Bool) : G.freq z * (𝔼 y, G.dens z x y) = 𝔼 y, G.edge z x y := by
    rw [mul_expect]
    refine expect_congr rfl fun y _ => ?_
    exact mul_div_cancel₀ _ (G.freq_pos z).ne'
  have heq : G.freq b * (𝔼 y, G.dens b x y) + G.freq (!b) * (𝔼 y, G.dens (!b) x y) = 1 := by
    rw [hw, hw, ← expect_add_distrib]
    simp only [he, Fintype.expect_const]
  rw [← close_marginal G b ht ht' h x, ← add_mul, freq_sum, one_mul] at heq
  exact heq

theorem regular [Nonempty X] [Nonempty Y] (G : Gadget X Y) {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) (h : ∀ b, Close (G.dens b) (mix G b t)) :
    Regular G where
  row b := row_one G b ht ht' (h b)
  col b y := by
    have hf : Close (G.flip.dens b) (mix G.flip b t) := by
      have hd (i : Bool) : G.flip.dens i = fun a c => G.dens i c a := by
        funext a c
        exact G.flip_dens i c a
      have hm : mix G.flip b t = fun a c => mix G b t c a := by
        funext a c
        simp only [mix, G.flip_dens]
      rw [hm, hd]
      exact (h b).flip
    simpa only [G.flip_dens] using row_one G.flip b ht ht' hf y

end Arbitrary.Nec
