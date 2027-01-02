module

public import Lifting.Balanced.SignedRank

@[expose] public section

/-! The parity rectangle precludes any uniform Fourier tail bound on a
factorable gadget. Both factors are Boolean, so this obstruction works
unchanged for ordinary, nonnegative and PSD rank one. -/
noncomputable section

namespace Balanced
open Finset
open scoped BigOperators
variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

namespace Signed

omit [Fintype X] in
private lemma prod_sign (a : X → ℝ) (h : ∀ x, a x = 1 ∨ a x = -1) (x : Fin n → X) :
    (∏ i, a (x i)) = 1 ∨ (∏ i, a (x i)) = -1 := by
  have ht : (∏ i, a (x i))^2 = 1 := by
    rw [← prod_pow]
    exact prod_eq_one (fun i _ => sign_sq (h _))
  by_cases hk : (∏ i, a (x i)) = 1
  · exact Or.inl hk
  · right
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hk)
    nlinarith

private lemma prod_mean (a : X → ℝ) (ha : (𝔼 i, a i) = 0) (hn : 0 < n) :
    (𝔼 x : Fin n → X, ∏ i, a (x i)) = 0 := by
  rw [tensorMean (fun _ => a)]
  simp [ha, hn.ne']

private def evenPar (a : X → ℝ) (x : Fin n → X) : ℝ := (1 + ∏ i, a (x i))/2

omit [Fintype X] in
private lemma even_values (a : X → ℝ) (ha : ∀ x, a x = 1 ∨ a x = -1)
    (x : Fin n → X) : evenPar a x = 0 ∨ evenPar a x = 1 := by
  unfold evenPar
  rcases prod_sign a ha x with h|h <;> norm_num [h]

private lemma even_mean [Nonempty X] (a : X → ℝ) (ha : (𝔼 i, a i) = 0) (hn : 0 < n) :
    (𝔼 x : Fin n → X, evenPar a x) = 1/2 := by
  unfold evenPar
  rw [← expect_div, expect_add_distrib, Fintype.expect_const, prod_mean a ha hn, add_zero]

private lemma even_cond [Nonempty Y] (b : Y → ℝ) (hb : ∀ y, b y = 1 ∨ b y = -1)
    (h : (𝔼 y, b y) = 0) (c : Fin n → ℝ) :
    (𝔼 y : Fin n → Y, evenPar b y * ∏ i, (1 + c i * b (y i))) =
      (1 + ∏ i, c i) / 2 := by
  have h₀ (i : Fin n) : (𝔼 y, (1 + c i * b y)) = 1 := by
    rw [expect_add_distrib, Fintype.expect_const, ← mul_expect, h, mul_zero, add_zero]
  have h₁ (i : Fin n) : (𝔼 y, b y * (1 + c i * b y)) = c i := by
    have hh (y : Y) : b y * (1 + c i * b y) = b y + c i := by
      rw [mul_add, mul_one, mul_left_comm, ← sq, sign_sq (hb y), mul_one]
    simp_rw [hh]
    rw [expect_add_distrib, h, Fintype.expect_const, zero_add]
  simp only [evenPar, div_mul_eq_mul_div, add_mul, one_mul, ← prod_mul_distrib]
  rw [← expect_div, expect_add_distrib, tensorMean (fun i y => 1 + c i * b y),
    tensorMean (fun i y => b y * (1 + c i * b y))]
  simp_rw [h₀, h₁]
  rw [prod_const_one]

lemma top_parity (hn : 0 < n) :
    fourier (fun z : Word n => (1+chi univ z)/4) univ = 1/4 := by
  have h₀ : (𝔼 z : Word n, chi univ z) = 0 := by
    exact prod_mean sgn (by rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]; norm_num [sgn]) hn
  have h₁ (z : Word n) : chi univ z * chi univ z = 1 := by
    rw [← sq]
    exact sign_sq (prod_sign sgn (by intro b; cases b <;> simp [sgn]) z)
  simp only [fourier, div_mul_eq_mul_div, add_mul, one_mul, h₁]
  rw [← expect_div, expect_add_distrib, h₀, Fintype.expect_const, zero_add]

end Signed

theorem parity_rectangle [Nonempty X] [Nonempty Y] (G : Gadget X Y)
    (hg : Factorable G) (hn : 0 < n) :
    ∃ (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ),
      (∀ x, u x = 0 ∨ u x = 1) ∧ (∀ y, v y = 0 ∨ v y = 1) ∧
      (𝔼 x, u x) = 1/2 ∧ (𝔼 y, v y) = 1/2 ∧
      profile G (fun x y => u x * v y) = (fun z => (1+chi univ z)/4) ∧
      fourier (profile G (fun x y => u x * v y)) univ = 1/4 := by
  obtain ⟨a,b,ha,hb,hab⟩ := hg
  have ha0 : (𝔼 x, a x) = 0 := by
    obtain ⟨y⟩ := ‹Nonempty Y›
    have hx := G.col y
    simp_rw [hab, ← expect_mul] at hx
    rcases hb y with h|h <;> simpa [h] using hx
  have hb0 : (𝔼 y, b y) = 0 := by
    obtain ⟨x⟩ := ‹Nonempty X›
    have hy := G.row x
    simp_rw [hab, ← mul_expect] at hy
    rcases ha x with h|h <;> simpa [h] using hy
  refine ⟨Signed.evenPar a, Signed.evenPar b, Signed.even_values a ha, Signed.even_values b hb,
    Signed.even_mean a ha0 hn, Signed.even_mean b hb0 hn, ?_⟩
  suffices H : profile G (fun (x : Fin n → X) y => Signed.evenPar a x * Signed.evenPar b y) =
      (fun z => (1+chi univ z)/4) by
    exact ⟨H, by rw [H, Signed.top_parity hn]⟩
  funext z
  have he (x : Fin n → X) :
      (𝔼 y : Fin n → Y, Signed.evenPar a x * Signed.evenPar b y *
        ∏ i, (1 + sgn (z i) * G.g (x i) (y i))) = Signed.evenPar a x * ((1+chi univ z)/2) := by
    simp_rw [hab, ← mul_assoc (sgn _), mul_assoc (Signed.evenPar a x), ← mul_expect]
    rw [Signed.even_cond b hb hb0 (fun i => sgn (z i) * a (x i)), prod_mul_distrib]
    unfold Signed.evenPar chi
    rcases Signed.prod_sign a ha x with h|h <;> rw [h] <;> ring
  unfold profile
  simp_rw [he]
  rw [← expect_mul, Signed.even_mean a ha0 hn]
  ring

end Balanced

