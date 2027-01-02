module

public import Lifting.Balanced.Basic

@[expose] public section

/-!
Fourier estimate for the swap action on words of pairs. The density need
not be uniform and may vanish. This allows the pair channel of any gadget.
-/

noncomputable section
namespace Balanced.Swap
open Finset
open scoped BigOperators

variable {n : ℕ} {Y I : Type}
abbrev Pairs (n : ℕ) (Y : Type) := Fin n → Y × Y
abbrev Masks (n : ℕ) := Finset (Fin n)

def act (z : Word n) (w : Pairs n Y) : Pairs n Y :=
  fun i => if z i then (w i).swap else w i

def shift (z t : Word n) : Word n := fun i => z i ^^ t i

theorem act_act (z t : Word n) (w : Pairs n Y) :
    act z (act t w) = act (shift z t) w := by
  funext i
  cases hz : z i <;> cases ht : t i <;> simp [act, shift, hz, ht]

def swapEquiv (z : Word n) : Pairs n Y ≃ Pairs n Y :=
  Function.Involutive.toPerm (act z) (by
    intro w
    funext i
    cases hs : z i <;> simp [act, hs])

def shiftEquiv (t : Word n) : Word n ≃ Word n :=
  Function.Involutive.toPerm (fun z => shift z t) (by
    intro z
    funext i
    cases hs : z i <;> cases ht : t i <;> simp [shift,hs,ht])

private lemma chi_shift (s : Masks n) (z t : Word n) :
    chi s (shift z t) = chi s z * chi s t := by
  unfold chi
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases hz : z i <;> cases ht : t i <;> norm_num [shift, sgn, hz, ht]

/-- Orthogonality of Boolean characters, summed over masks. -/
theorem chi_orthogonality (z t : Word n) :
    (∑ s : Masks n, chi s z * chi s t) =
      if z = t then (Fintype.card (Word n) : ℝ) else 0 := by
  let f := fun (i : Fin n) => sgn (z i) * sgn (t i)
  have he (i : Fin n) : f i + 1 = if z i = t i then 2 else 0 := by
    cases hz : z i <;> cases ht : t i <;> norm_num [f, sgn, hz, ht]
  have hs : (∑ s : Masks n, chi s z * chi s t) = ∏ i, (f i + 1) := by
    simpa only [chi, ← prod_mul_distrib, prod_const_one, mul_one] using
      (Fintype.prod_add f (fun _ => 1)).symm
  rw [hs]
  simp_rw [he]
  split
  · next h => subst t; simp [Word]
  · next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    exact ite_eq_right hi

theorem inversion (f : Word n → ℝ) (z : Word n) :
    ∑ s, fourier f s * chi s z = f z := by
  simp only [fourier, expect_mul, ← expect_sum_comm, mul_assoc, ← mul_sum, chi_orthogonality]
  rw [Fintype.expect_eq_sum_div_card]
  simp [mul_ite]

theorem parseval (f : Word n → ℝ) :
    ∑ s, (fourier f s)^2 = 𝔼 z, (f z)^2 := by
  calc
    _ = ∑ s, 𝔼 z, f z * (fourier f s * chi s z) := by
      refine sum_congr rfl fun s _ => ?_
      simp only [mul_left_comm (f _) (fourier f s), ← mul_expect, sq]
      rfl
    _ = _ := by simp only [← expect_sum_comm, ← mul_sum, inversion, sq]

theorem fourier_shift (f : Word n → ℝ) (s : Masks n) (t : Word n) :
    fourier (fun z => f (shift z t)) s = fourier f s * chi s t := by
  unfold fourier
  rw [expect_mul]
  symm
  refine Fintype.expect_equiv (shiftEquiv t) _ _ ?_
  intro z
  change f z * chi s z * chi s t = f (shift (shift z t) t) * chi s (shift z t)
  rw [show shift (shift z t) t = z from (shiftEquiv t).left_inv z, chi_shift, mul_assoc]

variable [Fintype Y] [Fintype I]

def Invariant (μ : Pairs n Y → ℝ) : Prop :=
  ∀ z w, μ (act z w) = μ w

theorem Invariant.integrate {μ : Pairs n Y → ℝ} (h : Invariant μ)
    (F : Pairs n Y → ℝ) (t : Word n) :
    (𝔼 w, μ w * F (act t w)) = 𝔼 w, μ w * F w := by
  refine Fintype.expect_equiv (swapEquiv t) _ _ ?_
  intro w
  change μ w * F (act t w) = μ (act t w) * F (act t w)
  rw [h]

def coeff (U : Pairs n Y → I → ℝ) (w : Pairs n Y) (s : Masks n) (i : I) : ℝ :=
  fourier (fun z => U (act z w) i) s

def corr (μ : Pairs n Y → ℝ) (U V : Pairs n Y → I → ℝ) (z : Word n) : ℝ :=
  𝔼 w, μ w * ∑ i, U (act z w) i * V w i

def energy (μ : Pairs n Y → ℝ) (U : Pairs n Y → I → ℝ) : ℝ :=
  𝔼 w, μ w * ∑ i, (U w i)^2

private lemma fourier_mix {Ω : Type} [Fintype Ω] (μ : Ω → ℝ)
    (F : Ω → Word n → I → ℝ) (s : Masks n) :
    fourier (fun z => 𝔼 w, μ w * ∑ i, F w z i) s =
      𝔼 w, μ w * ∑ i, fourier (fun z => F w z i) s := by
  simp only [fourier, expect_mul, mul_assoc, sum_mul, expect_sum_comm, mul_expect, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [expect_comm]

/-- Each Fourier coefficient pairs the two projections for the same character. -/
theorem corr_coeff {μ : Pairs n Y → ℝ} (h : Invariant μ)
    (U V : Pairs n Y → I → ℝ) (s : Masks n) :
    fourier (corr μ U V) s = 𝔼 w, μ w * ∑ i, coeff U w s i * coeff V w s i := by
  have h0 : fourier (corr μ U V) s = 𝔼 w, μ w * ∑ i, coeff U w s i * V w i := by
    unfold corr
    rw [fourier_mix μ (fun w z i => U (act z w) i * V w i)]
    refine expect_congr rfl fun w _ => congrArg (μ w * ·) (sum_congr rfl fun i _ => ?_)
    simp only [coeff, fourier, expect_mul, mul_right_comm _ (V w i)]
  have h1 (w : Pairs n Y) (t : Word n) (i : I) :
      coeff U (act t w) s i = coeff U w s i * chi s t := by
    simp only [coeff, act_act]
    exact fourier_shift (fun z => U (act z w) i) s t
  rw [h0]
  let F := fun w => ∑ i, coeff U w s i * V w i
  calc
    _ = 𝔼 t, 𝔼 w, μ w * F (act t w) := by
      simp_rw [h.integrate F]
      rw [Fintype.expect_const]
    _ = _ := by
      rw [expect_comm]
      refine expect_congr rfl fun w _ => ?_
      simp only [F, h1, ← mul_expect, expect_sum_comm]
      refine congrArg (μ w * ·) (sum_congr rfl fun i _ => ?_)
      rw [show coeff V w s i = (𝔼 t, V (act t w) i * chi s t) from rfl]
      rw [mul_expect]
      refine expect_congr rfl fun t _ => ?_
      ring

theorem energy_coeff {μ : Pairs n Y → ℝ} (h : Invariant μ)
    (U : Pairs n Y → I → ℝ) :
    (𝔼 w, μ w * ∑ s, ∑ i, (coeff U w s i)^2) = energy μ U := by
  let F := fun w => ∑ i, U w i ^ 2
  calc
    _ = 𝔼 w, 𝔼 t, μ w * F (act t w) := by
      refine expect_congr rfl fun w _ => ?_
      rw [sum_comm]
      simp only [coeff, parseval, F, expect_sum_comm, ← mul_expect]
    _ = _ := by
      rw [expect_comm]
      simp_rw [h.integrate F]
      rw [Fintype.expect_const]
      rfl

private lemma mixed_cs {W J : Type} [Fintype W] [Fintype J] (μ : W → ℝ)
    (hn : ∀ w, 0 ≤ μ w) (a b : W → J → ℝ) :
    (𝔼 w, μ w * ∑ j, |a w j * b w j|)^2 ≤
     (𝔼 w, μ w * ∑ j, a w j ^ 2) * (𝔼 w, μ w * ∑ j, b w j ^ 2) := by
  simp only [Fintype.expect_eq_sum_div_card, div_pow, div_mul_div_comm, sq (Fintype.card W : ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have cs := sum_mul_sq_le_sq_mul_sq univ
    (fun p : W × J => √(μ p.1) * |a p.1 p.2|)
    (fun p => √(μ p.1) * |b p.1 p.2|)
  simp only [Fintype.sum_prod_type, mul_mul_mul_comm (√(μ _)) _ (√(μ _)), ← sq (√(μ _)),
    mul_pow, Real.sq_sqrt (hn _), sq_abs, ← mul_sum, ← abs_mul] at cs
  exact cs

/-- Dimension-free Fourier ℓ₁ transfer, stated in squared form to avoid any
positivity or non-vanishing assumptions on the energies. -/
theorem fourier_transfer {μ : Pairs n Y → ℝ} (h : Invariant μ) (hn : ∀ w, 0 ≤ μ w)
    (U V : Pairs n Y → I → ℝ) :
    (∑ s, |fourier (corr μ U V) s|)^2 ≤ energy μ U * energy μ V := by
  have hle : (∑ s, |fourier (corr μ U V) s|) ≤
      𝔼 w, μ w * ∑ s, ∑ i, |coeff U w s i * coeff V w s i| := by
    simp_rw [corr_coeff h]
    rw [show (𝔼 w, μ w * ∑ s, ∑ i, |coeff U w s i * coeff V w s i|) =
       ∑ s, 𝔼 w, μ w * ∑ i, |coeff U w s i * coeff V w s i| by
         simp only [mul_sum,expect_sum_comm]]
    refine sum_le_sum fun s _ => (abs_expect_le _ _).trans ?_
    refine expect_le_expect (fun w _ => ?_)
    rw [abs_mul, abs_of_nonneg (hn _)]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (hn _)
  apply (pow_le_pow_left₀ (sum_nonneg fun s _ => abs_nonneg _) hle 2).trans
  rw [← energy_coeff h U, ← energy_coeff h V]
  simpa only [Fintype.sum_prod_type] using mixed_cs μ hn
    (fun w (p : Masks n × I) => coeff U w p.1 p.2)
    (fun w (p : Masks n × I) => coeff V w p.1 p.2)

end Balanced.Swap
