import Lifting.Strengthening.FourierRow
import Lifting.Strengthening.FourierSelect

/-! Prescribe six input coordinates. This event is rare at both bias tests
and retains a fixed fraction of the exponential growth of the phase norm. -/
noncomputable section
namespace Arbitrary.Fourier
open Finset Filter
open Balanced (Word fourier sgn chi weightedMass)
open Balanced.Swap (DegreeLT)
open Balanced.Signed (tensorMean)
open scoped BigOperators
variable {n : ℕ}
variable {X Y : Type} [Fintype X] [Fintype Y]

lemma cylinder (x₀ : X) (hn : 6 ≤ n) :
    ∃ e : (Fin n → X) → ℝ, (∀ x, e x = 0 ∨ e x = 1) ∧
      ∀ D : X → ℝ, (𝔼 x, e x * ∏ i, D (x i)) =
        (D x₀ / Fintype.card X)^6 * (𝔼 x, D x)^(n-6) := by
  classical
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using hn)
  let l (i : Fin n) (x : X) : ℝ := if i ∈ s then (if x = x₀ then 1 else 0) else 1
  refine ⟨fun x => ∏ i, l i (x i), ?_, ?_⟩
  · intro x
    by_cases h : ∃ i, l i (x i) = 0
    · obtain ⟨i,hi⟩ := h
      exact Or.inl (prod_eq_zero (mem_univ i) hi)
    · push Not at h
      refine Or.inr (prod_eq_one fun i _ => ?_)
      have hi := h i
      unfold l at hi ⊢
      split_ifs at * <;> simp_all
  · intro D
    have h (i : Fin n) : (𝔼 x, l i x * D x) =
        if i ∈ s then D x₀ / Fintype.card X else 𝔼 x, D x := by
      by_cases hi : i ∈ s
      · rw [Fintype.expect_eq_sum_div_card]
        simp [l, hi,ite_mul]
      · simp [l,hi]
    simp only [← prod_mul_distrib,tensorMean (fun i x => l i x * D x),h]
    rw [prod_ite, filter_mem_eq_inter,univ_inter,filter_notMem_eq_sdiff,← compl_eq_univ_sdiff,
      prod_const,prod_const,card_compl,Fintype.card_fin,hs]

lemma card_two [Nonempty X] (G : Gadget X Y) (hne : row G false ≠ row G true) :
    2 ≤ (Fintype.card X : ℝ) := by
  suffices h : 2 ≤ Fintype.card X by exact_mod_cast h
  by_contra! h
  have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  apply hne
  funext x
  have h₁ (b : Bool) : row G b x = 1 := by
    rw [← G.dens_mean b]
    convert (Fintype.expect_const (ι := X) (row G b x)).symm using 1
    exact expect_congr rfl fun z _ => by rw [Subsingleton.elim z x]; rfl
  rw [h₁, h₁]


lemma mix_cap [Nonempty X] [Nonempty Y] (G : Gadget X Y)
    (hne : row G false ≠ row G true) (x₀ : X) (hx : avg G x₀ ≤ 1)
    (b : Bool) {t : ℝ} (ht : 7/16 ≤ t) (ht' : t ≤ 9/16) :
    ((𝔼 y, Nec.mix G b t x₀ y)/(Fintype.card X:ℝ))^6 ≤ 1/8 := by
  have hD : 0 < 𝔼 y, Nec.mix G b t x₀ y :=
    expect_pos (fun y _ => Nec.mix_pos G b (by linarith) (by linarith) x₀ y) univ_nonempty
  have hr (c : Bool) : 0 ≤ row G c x₀ := expect_nonneg fun _ _ => G.dens_nonneg _ _ _
  have hsum : row G b x₀ + row G (!b) x₀ ≤ 2 := by
    unfold avg at hx
    cases b <;> simp <;> linarith
  have hm : (𝔼 y, Nec.mix G b t x₀ y) ≤ 9/8 := by
    simp only [Nec.mix,expect_add_distrib,← mul_expect]
    change (1-t) * row G b x₀ + t * row G (!b) x₀ ≤ _
    linarith [mul_le_mul_of_nonneg_right (show 1-t ≤ 9/16 by linarith) (hr b),
      mul_le_mul_of_nonneg_right ht' (hr (!b))]
  have ha : (𝔼 y, Nec.mix G b t x₀ y)/(Fintype.card X:ℝ) ≤ 9/16 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [card_two G hne]
  exact (pow_le_pow_left₀ (by positivity) ha 6).trans (by norm_num)


lemma noise_rows (G : Gadget X Y) (b : Bool) (t : ℝ) (u : (Fin n → X) → ℝ) :
    noiseAt b t (profile G (fun x _ => u x)) =
      𝔼 x, u x * ∏ i, 𝔼 y, Nec.mix G b t (x i) y := by
  have h := Nec.test_noise G b t u (fun _ => 1)
  simp only [mul_one,Nec.test] at h
  rw [h]
  refine expect_congr rfl fun x _ => ?_
  rw [← mul_expect,tensorMean (fun i y => Nec.mix G b t (x i) y)]

lemma perturb [Nonempty X] [Nonempty Y] (G : Gadget X Y)
    (hne : row G false ≠ row G true) (x₀ : X) (hx : avg G x₀ ≤ 1)
    (b : Bool) {t : ℝ} (ht : 7/16 ≤ t) (ht' : t ≤ 9/16)
    {T u e : (Fin n → X) → ℝ}
    (hT : ∀ x, T x = 0 ∨ T x = 1) (hu : ∀ x, u x = 0 ∨ u x = 1)
    (he : ∀ x, e x = 0 ∨ e x = 1) (huT : ∀ x, e x = 0 → u x = T x)
    (hc : ∀ D : X → ℝ, (𝔼 x, e x * ∏ i, D (x i)) =
        (D x₀ / Fintype.card X)^6 * (𝔼 x, D x)^(n-6)) :
    noiseAt b t (profile G (fun x _ => u x)) ≤
      noiseAt b t (profile G (fun x _ => T x)) + 1/8 := by
  let D := fun x => 𝔼 y, Nec.mix G b t x y
  have hd (x) : 0 ≤ D x :=
    expect_nonneg fun y _ => (Nec.mix_pos G b (by linarith) (by linarith) x y).le
  have hm : (𝔼 x, e x * ∏ i, D (x i)) ≤ 1/8 := by
    rw [hc,show (𝔼 x, D x) = 1 from Nec.mix_mean G b t,one_pow,mul_one]
    exact mix_cap G hne x₀ hx b ht ht'
  rw [noise_rows,noise_rows]
  apply le_trans _ (add_le_add_right hm _)
  rw [← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => hd _)
  rcases he x with h0|h1
  · simp [huT x h0,h0]
  · rcases hu x with h|h <;> rcases hT x with k|k <;> norm_num [h,k,h1]

end Arbitrary.Fourier
