import Lifting.Balanced.PositiveMain

/-! Independent resampling of letters gives a weighted Fourier bound
at the same exponent as the positive split. -/
noncomputable section
namespace Balanced.Positive
open Finset Config
open scoped BigOperators
set_option linter.concreteInstances false
variable [cfg : Config]

variable {n : ℕ} {X Y : Type} [Fintype X] [Fintype Y] {θ : ℝ}

open scoped Classical

def kern (θ : ℝ) (x y : X) : ℝ :=
  (1 - θ) + if x = y then θ * Fintype.card X else 0

omit cfg in
lemma mean_kern [Nonempty X] (θ : ℝ) (u : X → ℝ) (x : X) :
    (𝔼 y, u y * kern θ x y) = (1 - θ) * (𝔼 y, u y) + θ * u x := by
  unfold kern
  simp only [mul_add, expect_add_distrib, ← expect_mul, mul_ite, mul_zero]
  rw [Fintype.expect_eq_sum_div_card (f := fun y => if x = y then u y * (θ * Fintype.card X) else 0)]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  field_simp

def noise (θ : ℝ) (u : (Fin n → X) → ℝ) (x : Fin n → X) :=
  𝔼 y, u y * ∏ i, kern θ (x i) (y i)

omit cfg in
lemma noise_cons [Nonempty X] (θ : ℝ) (u : (Fin (n+1) → X) → ℝ) (x : Fin n → X) (i : X) :
    noise θ u (Fin.cons i x) =
      noise θ (fun y : Fin n → X => (1-θ) * (𝔼 j, u (Fin.cons j y)) + θ * u (Fin.cons i y)) x := by
  unfold noise
  rw [Signed.mean_cons]
  apply expect_congr rfl
  intro y _
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_assoc,
    ← expect_mul, mean_kern]

lemma noise_lp [Nonempty X] (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hn : (2-p)*((Fintype.card X:ℝ)+2) ≤ 1-θ^2)
    (u : (Fin n → X) → ℝ) (hu : ∀ x, 0 ≤ u x) :
    (𝔼 x, (noise θ u x)^2) ≤ (normp p u)^2 := by
  induction n with
  | zero =>
    rw [zero_norm p1 u hu (default : Fin 0 → X)]
    simp [noise]
  | succ n ih =>
    let f (i : X) (y : Fin n → X) := (1-θ) * (𝔼 j, u (Fin.cons j y)) + θ * u (Fin.cons i y)
    let U (y : Fin n → X) (i : X) := u (Fin.cons i y)
    have hdom (y : Fin n → X) :
        ∑ i, unif X i * (f i y)^2 ≤ (normp p (U y))^2 := by
      refine le_trans (le_of_eq ?_) (finite_bound (sq_nonneg θ) (by nlinarith) hn (U y)
        (fun _ => hu _))
      change avg (unif X) (fun i => (f i y)^2) = _
      rw [avg_unif]
      unfold f U
      simp only [add_sq, mul_pow, expect_add_distrib, Fintype.expect_const, ← mul_expect]
      ring
    have h := mixed (unif_law _) (unif X) (unif_law _).nn f (fun y => normp p (U y)) hdom
    rw [repeated] at h
    simp only [lp_eq_normp] at h
    rw [Signed.mean_cons, expect_comm, cons_norm]
    refine le_trans ?_ h
    rw [← avg_unif]
    apply sum_le_sum
    intro i _
    refine mul_le_mul_of_nonneg_left ?_ ((unif_law _).nn _)
    simp_rw [noise_cons]
    exact ih (f i) (fun _ => add_nonneg (mul_nonneg (by linarith) (expect_nonneg
      (fun _ _ => hu _))) (mul_nonneg hθ (hu _)))

omit cfg in
lemma eigen [Nonempty X] (θ : ℝ) (u : (Fin n → X) → ℝ)
    (s : Finset (Fin n)) (h : Fin n → X → ℝ) (hc : ∀ i, (𝔼 a, h i a) = 0) :
    (𝔼 x, noise θ u x * ∏ i ∈ s, h i (x i)) =
    θ^s.card * 𝔼 x, u x * ∏ i ∈ s, h i (x i) := by
  simp only [noise, expect_mul]
  rw [expect_comm, mul_expect]
  refine expect_congr rfl fun x _ => ?_
  let b (i : Fin n) (y : X) := if i ∈ s then h i y else 1
  have hs (a : Fin n → X) : (∏ i ∈ s, h i (a i)) = ∏ i, b i (a i) := by
    simp [b, prod_ite_mem]
  have hh (i : Fin n) :
      (𝔼 a, kern θ a (x i) * b i a) = if i ∈ s then θ * h i (x i) else 1 := by
    have hk (a : X) : kern θ a (x i) * b i a = b i a * kern θ (x i) a := by
      rw [mul_comm]
      simp [kern, eq_comm]
    simp_rw [hk]
    rw [mean_kern]
    by_cases hi : i ∈ s <;> simp [hi,b,hc]
  simp only [hs, mul_assoc, ← mul_expect, ← prod_mul_distrib]
  rw [Signed.tensorMean (fun i a => kern θ a (x i) * b i a)]
  simp_rw [hh]
  rw [prod_ite_mem, univ_inter, prod_mul_distrib,prod_const,← hs]
  ring

omit cfg in
lemma eigen_pair [Nonempty X] [Nonempty Y] (G : Gadget X Y) (θ : ℝ)
    (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ) (s : Finset (Fin n)) :
    fourier (profile G (fun x y => noise θ u x * noise θ v y)) s =
      (θ^2)^s.card * fourier (profile G (fun x y => u x * v y)) s := by
  have aux (x : Fin n → X) :
      (𝔼 y, noise θ v y * ∏ i ∈ s, G.g (x i) (y i)) =
        θ^s.card * 𝔼 y, v y * ∏ i ∈ s, G.g (x i) (y i) :=
    eigen θ v s (fun i => G.g (x i)) (fun _ => G.row _)
  have aux' (y : Fin n → Y) :
      (𝔼 x, noise θ u x * ∏ i ∈ s, G.g (x i) (y i)) =
        θ^s.card * 𝔼 x, u x * ∏ i ∈ s, G.g (x i) (y i) :=
    eigen θ u s (fun i a => G.g a (y i)) (fun _ => G.col _)
  rw [Signed.fourier_profile, Signed.fourier_profile]
  simp only [mul_assoc, ← mul_expect, aux]
  simp only [mul_expect]
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  have id' (x : Fin n → X) (y : Fin n → Y) (f : (Fin n → X) → ℝ) (a : ℝ) :
      f x * (a * (v y * ∏ i ∈ s, G.g (x i) (y i))) =
      a * (v y * (f x * ∏ i ∈ s, G.g (x i) (y i))) := by ring
  apply expect_congr rfl
  intro y _
  simp only [id', ← mul_expect, aux']
  rw [← pow_mul, mul_comm 2, pow_mul]
  simp only [mul_expect]
  exact expect_congr rfl fun _ _ => by ring

def FourierBudget (G : Gadget X Y) (l q : ℝ) : Prop :=
  ∀ {n : ℕ} (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ),
    (∀ x, 0 ≤ u x) → (∀ y, 0 ≤ v y) →
    weightedMass l (profile G (fun x y => u x * v y)) ≤ normp q u * normp q v

theorem noise_budget [Nonempty X] [Nonempty Y] (G : Gadget X Y)
    {l : ℝ} (hl : 1 < l) (hs : Spectral G l)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hX : (2-p)*((Fintype.card X:ℝ)+2) ≤ 1-θ^2)
    (hY : (2-p)*((Fintype.card Y:ℝ)+2) ≤ 1-θ^2) :
    FourierBudget G (l * θ^2) p := by
  intro n u v hu hv
  have h := Signed.rankOne (by linarith : 0 ≤ l) hs (noise θ u) (noise θ v)
  refine le_trans ?_ (h.trans (mul_le_mul
    (Real.sqrt_le_iff.mpr ⟨Real.rpow_nonneg (expect_nonneg (fun _ _ =>
       Real.rpow_nonneg (abs_nonneg _) _)) _, noise_lp hθ hθ' hX u hu⟩)
    (Real.sqrt_le_iff.mpr ⟨Real.rpow_nonneg (expect_nonneg (fun _ _ =>
       Real.rpow_nonneg (abs_nonneg _) _)) _, noise_lp hθ hθ' hY v hv⟩)
    (Real.sqrt_nonneg _) (by unfold normp; positivity)))
  exact le_of_eq (sum_congr rfl fun s _ => by
    rw [eigen_pair, abs_mul,abs_of_nonneg (pow_nonneg (sq_nonneg θ) _), mul_pow,mul_assoc])

omit cfg in
/-- Both estimates use a single common exponent. -/
theorem calibrated [Nonempty X] [Nonempty Y] (G : Gadget X Y)
    (h : ¬ Factorable G) :
    ∃ p γ l : ℝ, 1 < p ∧ p < 2 ∧ 1 < γ ∧ 1 < l ∧ Step G γ p ∧ FourierBudget G l p := by
  obtain ⟨κ,hκ,hlt,⟨P⟩⟩ := G.hasPairing h
  obtain ⟨l,hl,hs⟩ := (exists_spectral_iff G).mpr h
  have hll : 0 < l := by linarith
  let δ := (1-κ)/32
  have hδ : 0 < δ := by unfold δ; linarith
  have hδ' : δ ≤ 1/10 := by unfold δ; linarith
  let b := min δ ((1-1/l)/2)
  have hb : 0 < b := lt_min hδ (by linarith [div_lt_self (by norm_num : (0:ℝ)<1) hl])
  have hsmall : b ≤ δ := min_le_left _ _
  let n := (Fintype.card X:ℝ) + Fintype.card Y + 2
  have hn : 1 ≤ n := by
    unfold n
    have : 0 ≤ (Fintype.card X:ℝ) := by positivity
    have : 0 ≤ (Fintype.card Y:ℝ) := by positivity
    linarith
  have hn' : 0 < n := by linarith
  let t := b / n
  have ht : 0 < t := div_pos hb hn'
  have ht' : t ≤ b := div_le_self hb.le hn
  obtain ⟨N,hN⟩ := exists_nat_gt (32 / δ)
  let inner : Config := ⟨2-t,δ,N,by linarith,by linarith,hδ,hδ',
    ((div_lt_iff₀ hδ).mp hN).le⟩
  have hlim : δ ≤ 1 - a * κ := by
    change δ ≤ 1 - (1+16*δ)*κ
    have : δ*κ ≤ δ := mul_le_of_le_one_right hδ.le hlt.le
    unfold δ at *
    linarith
  have hcap (k : ℝ) (hk : k ≤ n) : (2 - p)*k ≤ b := by
    change (2 - (2-t))*k ≤ b
    rw [sub_sub_cancel]
    apply le_trans (mul_le_mul_of_nonneg_left hk ht.le)
    rw [show t = b/n from rfl, div_mul_cancel₀ _ hn'.ne']
  have hX := hcap ((Fintype.card X:ℝ)+2) (by
    unfold n
    linarith [show (0:ℝ) ≤ Fintype.card Y by positivity])
  have hY := hcap ((Fintype.card Y:ℝ)+2) (by
    unfold n
    linarith [show (0:ℝ) ≤ Fintype.card X by positivity])
  let θ := Real.sqrt (1-b)
  have he : θ^2 = 1-b := Real.sq_sqrt (by linarith)
  have ht1 : θ ≤ 1 := by nlinarith
  have hbonus : 1 < l * θ^2 := by
    rw [he, mul_comm, ← div_lt_iff₀ hll]
    linarith [show b ≤ (1-1/l)/2 from min_le_right _ _]
  refine ⟨p,gain,l*θ^2,p1,p2,gain_gt,hbonus,step_fixed P hκ (by linarith) ?_
    (hX.trans (hsmall.trans hlim)) (hY.trans (hsmall.trans hlim)),
    noise_budget G hl hs (Real.sqrt_nonneg _) ht1 (by linarith) (by linarith)⟩
  change 2-(2-t) ≤ δ
  linarith

end Balanced.Positive
