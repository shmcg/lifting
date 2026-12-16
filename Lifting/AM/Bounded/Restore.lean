/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Noise

/-!
# Restoring orientation accuracy by changing the noise rate

A two-step bit-flip channel recovers the old noise law exactly. Its
conditional expectation contracts variance by a dimension-independent
factor, so thresholding the local average restores the orientation gap.
-/

@[expose] public section
noncomputable section
namespace UAM.Bounded

variable {n : ℕ} {p q τ : ℝ}

def noiseVariance (τ : ℝ) (D : W n) (f : W n → ℝ) : ℝ :=
  smooth τ D (fun E => (f E)^2) - (smooth τ D f)^2

lemma noiseVariance_eq (τ : ℝ) (D : W n) (f : W n → ℝ) :
    noiseVariance τ D f = smooth τ D (fun E => (f E - smooth τ D f)^2) := by
  have e (x u : ℝ) : (x-u)^2 = x^2 - x * (2*u) + u^2 := by ring
  simp only [noiseVariance, e, smooth_add, smooth_sub, smooth_mul_right, smooth_const]
  ring

private lemma var_join (p : ℝ) (d : Bool) (D : W n) (f : W (n+1) → ℝ) :
    noiseVariance p (joinBit d D) f =
      (1-p) * noiseVariance p D (fun E => f (joinBit d E)) +
      p * noiseVariance p D (fun E => f (joinBit (!d) E)) +
      p*(1-p)*(smooth p D (fun E => f (joinBit d E)) -
        smooth p D (fun E => f (joinBit (!d) E)))^2 := by
  unfold noiseVariance
  rw [smooth_joinBit, smooth_joinBit p d D f]
  ring

private def mix (q : ℝ) (f g : W n → ℝ) (E : W n) : ℝ := (1-q)*f E + q*g E

private lemma smooth_mix (p q : ℝ) (D : W n) (f g : W n → ℝ) :
    smooth p D (mix q f g) = (1-q) * smooth p D f + q * smooth p D g := by
  unfold mix
  rw [smooth_add, smooth_mul, smooth_mul]

private lemma var_mix (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (D : W n) (f g : W n → ℝ) :
    noiseVariance p D (mix q f g) ≤
      (1-q) * noiseVariance p D f + q * noiseVariance p D g := by
  rw [noiseVariance_eq, smooth_mix, noiseVariance_eq, noiseVariance_eq]
  conv_rhs => rw [← smooth_mul, ← smooth_mul, ← smooth_add]
  apply smooth_mono hp hp'
  intro E
  unfold mix
  linear_combination mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hq'))
    (sq_nonneg ((f E - smooth p D f) - (g E - smooth p D g)))

private lemma compose (h : p + q - 2*p*q = τ) (a b : ℝ) :
    (1-p)*((1-q)*a+q*b)+p*((1-q)*b+q*a) = (1-τ)*a+τ*b := by
  rw [← h]
  ring

private def blurred (q : ℝ) (f : W n → ℝ) (D : W n) := smooth q D f

private lemma restrict_blurred (q : ℝ) (f : W (n+1) → ℝ) (d : Bool) :
    (fun E => blurred q f (joinBit d E)) =
      mix q (blurred q (fun E => f (joinBit d E))) (blurred q (fun E => f (joinBit (!d) E))) := by
  funext E
  exact smooth_joinBit q d E f

private lemma smooth_blurred (h : p + q - 2*p*q = τ) (D : W n) (f : W n → ℝ) :
    smooth p D (blurred q f) = smooth τ D f := by
  induction n with
  | zero =>
    have hu (a : ℝ) (g : W 0 → ℝ) : smooth a D g = g D := by
      rw [show g = (fun _ => g D) from funext (fun X => congrArg g (Subsingleton.elim X D))]
      simp
    rw [hu, hu]
    exact hu _ _
  | succ n ih =>
    obtain ⟨d,T,rfl⟩ : ∃ d : Bool, ∃ T : W n, D = joinBit d T :=
      ⟨D 0, Fin.tail D, (Fin.cons_self_tail D).symm⟩
    rw [smooth_joinBit, smooth_joinBit τ d T f, restrict_blurred, restrict_blurred q f (!d),
      Bool.not_not, smooth_mix, smooth_mix, ih, ih]
    exact compose h _ _

private lemma contract_head {ρ : ℝ}
    (hc : p*(1-p)*(1-2*q)^2 ≤ ρ*(τ*(1-τ))) (a b : ℝ) :
    p*(1-p) * ((1-q)*a+q*b - ((1-q)*b+q*a))^2 ≤ ρ*(τ*(1-τ)*(a-b)^2) := by
  rw [show (1-q)*a+q*b - ((1-q)*b+q*a) = (1-2*q)*(a-b) by ring,
    mul_pow, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

private lemma var_contract {ρ : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1) (h : p + q - 2*p*q = τ)
    (hc : p*(1-p)*(1-2*q)^2 ≤ ρ*(τ*(1-τ)))
    (D : W n) (f : W n → ℝ) :
    noiseVariance p D (blurred q f) ≤ ρ * noiseVariance τ D f := by
  induction n with
  | zero =>
    have hv (a : ℝ) (g : W 0 → ℝ) : noiseVariance a D g = 0 := by
      rw [show g = (fun _ => g D) from funext (fun X => congrArg g (Subsingleton.elim X D))]
      simp [noiseVariance]
    rw [hv, hv, mul_zero]
  | succ n ih =>
    obtain ⟨d,T,rfl⟩ : ∃ d : Bool, ∃ T : W n, D = joinBit d T :=
      ⟨D 0, Fin.tail D, (Fin.cons_self_tail D).symm⟩
    let u := fun E : W n => f (joinBit d E)
    let v := fun E : W n => f (joinBit (!d) E)
    let x := blurred q u
    let y := blurred q v
    have step :
        (1-p) * noiseVariance p T (mix q x y) + p * noiseVariance p T (mix q y x) ≤
          ρ * ((1-τ) * noiseVariance τ T u + τ * noiseVariance τ T v) := by
      have e := add_le_add
        (mul_le_mul_of_nonneg_left (var_mix hp hp' hq hq' T x y) (sub_nonneg.mpr hp'))
        (mul_le_mul_of_nonneg_left (var_mix hp hp' hq hq' T y x) hp)
      rw [compose h] at e
      refine e.trans ?_
      rw [mul_add, mul_left_comm ρ, mul_left_comm ρ]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih T u) (sub_nonneg.mpr ht'))
        (mul_le_mul_of_nonneg_left (ih T v) ht)
    rw [var_join, var_join τ d T f, restrict_blurred, restrict_blurred q f (!d),
      Bool.not_not, smooth_mix, smooth_mix, smooth_blurred h, smooth_blurred h, mul_add ρ]
    exact add_le_add step (contract_head hc _ _)

/-- The extra noise required after the first noise rate drops by a factor 512. -/
def refreshRate (τ : ℝ) : ℝ := (τ-τ/512)/(1-2*(τ/512))

private lemma refresh_facts (hτ : 0 < τ) (hu : τ ≤ 1/100) :
    0 ≤ refreshRate τ ∧ refreshRate τ ≤ 1 ∧
      τ/512 + refreshRate τ - 2*(τ/512)*refreshRate τ = τ ∧
      τ/512*(1-τ/512)*(1-2*refreshRate τ)^2 ≤ (1/500)*(τ*(1-τ)) := by
  have hd : 0 < 1-2*(τ/512) := by linarith
  have hq : 0 ≤ refreshRate τ := div_nonneg (by linarith) hd.le
  have hq' : refreshRate τ ≤ 1 := by
    rw [refreshRate, div_le_iff₀ hd]
    linarith
  refine ⟨hq, hq', ?_, ?_⟩
  · have he : refreshRate τ * (1-2*(τ/512)) = τ-τ/512 := div_mul_cancel₀ _ hd.ne'
    linear_combination he
  · have hs : (1-2*refreshRate τ)^2 ≤ 1 := by
      nlinarith [mul_nonneg hq (sub_nonneg.mpr hq')]
    have hp : 0 ≤ τ/512*(1-τ/512) :=
      mul_nonneg (by positivity) (by linarith)
    refine (mul_le_of_le_one_right hp hs).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hu hτ.le]

/-- A second round of averaging exactly recovers the old mean. -/
theorem smooth_refresh (hτ : 0 < τ) (hu : τ ≤ 1/100) (D : W n) (f : W n → ℝ) :
    smooth (τ/512) D (fun E => smooth (refreshRate τ) E f) = smooth τ D f :=
  smooth_blurred (refresh_facts hτ hu).2.2.1 D f

/-- Variance contracts under the same averaging. The bound is uniform in
the split and dimension and holds for arbitrary real functions. -/
theorem refresh_variance (hτ : 0 < τ) (hu : τ ≤ 1/100) (D : W n) (f : W n → ℝ) :
    noiseVariance (τ/512) D (fun E => smooth (refreshRate τ) E f) ≤
      (1/500) * noiseVariance τ D f := by
  obtain ⟨hq,hq',h,hc⟩ := refresh_facts hτ hu
  exact var_contract (by positivity) (by linarith) hq hq' hτ.le (by linarith) h hc D f

private lemma small_variance (hτ : 0 < τ) (hu : τ ≤ 1/100)
    (D : W n) {f : W n → ℝ} (hf : ∀ E, 0 ≤ f E ∧ f E ≤ 1) :
    smooth (τ/512) D (fun E => (smooth (refreshRate τ) E f - smooth τ D f)^2) ≤
      1/2000 := by
  have hvar := refresh_variance hτ hu D f
  rw [noiseVariance_eq, smooth_refresh hτ hu] at hvar
  refine hvar.trans ?_
  have h := smooth_mono hτ.le (by linarith : τ ≤ 1) D
    (f := fun E => (f E)^2) (g := f)
    (fun E => by nlinarith [(hf E).1, (hf E).2])
  unfold noiseVariance
  linarith [sq_nonneg (smooth τ D f - 1/2)]

/-- Reorient a label by thresholding the local mean at the new split. -/
def restore (τ : ℝ) (f : W n → ℝ) (E : W n) : ℝ :=
  if 1/2 ≤ smooth (refreshRate τ) E f then 1 else 0

theorem restore_bound (τ : ℝ) (f : W n → ℝ) (E : W n) :
    0 ≤ restore τ f E ∧ restore τ f E ≤ 1 := by
  unfold restore
  split <;> norm_num

theorem restore_low {D : W n} {f : W n → ℝ} (hτ : 0 < τ) (hu : τ ≤ 1/100)
    (hf : ∀ E, 0 ≤ f E ∧ f E ≤ 1) (h : smooth τ D f ≤ 0.24) :
    smooth (τ/512) D (restore τ f) ≤ 0.01 := by
  have hm := smooth_mono (by positivity : 0 ≤ τ/512) (by linarith : τ/512 ≤ 1) D
    (f := restore τ f)
    (g := fun E => 16 * (smooth (refreshRate τ) E f - smooth τ D f)^2) (by
      intro E
      unfold restore
      split
      · have hq : 1/4 ≤ smooth (refreshRate τ) E f - smooth τ D f := by linarith
        nlinarith
      · positivity)
  rw [smooth_mul] at hm
  linarith only [hm, small_variance hτ hu D hf]

theorem restore_high {D : W n} {f : W n → ℝ} (hτ : 0 < τ) (hu : τ ≤ 1/100)
    (hf : ∀ E, 0 ≤ f E ∧ f E ≤ 1) (h : 0.76 ≤ smooth τ D f) :
    0.99 ≤ smooth (τ/512) D (restore τ f) := by
  have hm := smooth_mono (by positivity : 0 ≤ τ/512) (by linarith : τ/512 ≤ 1) D
    (f := fun E => 1 - restore τ f E)
    (g := fun E => 16 * (smooth (refreshRate τ) E f - smooth τ D f)^2) (by
      intro E
      unfold restore
      split
      · rw [sub_self]; positivity
      · have hq : smooth (refreshRate τ) E f - smooth τ D f ≤ -(1/4) := by linarith
        nlinarith)
  rw [smooth_mul, smooth_sub, smooth_const] at hm
  linarith only [hm, small_variance hτ hu D hf]

end UAM.Bounded
