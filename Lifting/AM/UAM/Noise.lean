/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Base

/-!
# Smoothing functions of the split
The product expectation and a pointwise Bessel inequality.
-/

@[expose] public section

namespace UAM
open Finset
noncomputable section
variable {n : ℕ} {τ : ℝ}

def bitProb (τ : ℝ) (d e : Bool) : ℝ := if d = e then 1 - τ else τ

def noiseWt (τ : ℝ) (D E : W n) : ℝ := ∏ i, bitProb τ (D i) (E i)

def smooth (τ : ℝ) (D : W n) (f : W n → ℝ) : ℝ := ∑ E, noiseWt τ D E * f E

lemma noiseWt_nonneg (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (D E : W n) : 0 ≤ noiseWt τ D E := by
  apply prod_nonneg
  intro i _
  unfold bitProb
  split <;> linarith

@[simp] lemma noiseWt_sum (τ : ℝ) (D : W n) : ∑ E, noiseWt τ D E = 1 := by
  unfold noiseWt
  rw [← Fintype.prod_sum (fun (i : Fin n) (e : Bool) => bitProb τ (D i) e)]
  apply Finset.prod_eq_one
  intro i _
  rw [Fintype.sum_bool]
  cases D i <;> simp [bitProb]

@[simp] lemma smooth_const (τ : ℝ) (D : W n) (a : ℝ) : smooth τ D (fun _ => a) = a := by
  simp [smooth, ← Finset.sum_mul]

lemma smooth_add (τ : ℝ) (D : W n) (f g : W n → ℝ) :
    smooth τ D (fun E => f E + g E) = smooth τ D f + smooth τ D g := by
  simp [smooth, mul_add, sum_add_distrib]

lemma smooth_sub (τ : ℝ) (D : W n) (f g : W n → ℝ) :
    smooth τ D (fun E => f E - g E) = smooth τ D f - smooth τ D g := by
  simp [smooth, mul_sub, sum_sub_distrib]

lemma smooth_mul (τ : ℝ) (D : W n) (a : ℝ) (f : W n → ℝ) :
    smooth τ D (fun E => a * f E) = a * smooth τ D f := by
  simp [smooth, Finset.mul_sum, mul_left_comm a]

lemma smooth_mul_right (τ : ℝ) (D : W n) (f : W n → ℝ) (a : ℝ) :
    smooth τ D (fun E => f E * a) = smooth τ D f * a := by
  simp only [smooth, ← mul_assoc, Finset.sum_mul]

lemma smooth_mono (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (D : W n) {f g : W n → ℝ}
    (h : ∀ E, f E ≤ g E) : smooth τ D f ≤ smooth τ D g := by
  exact Finset.sum_le_sum fun E _ => mul_le_mul_of_nonneg_left (h E) (noiseWt_nonneg hτ hτ' D E)

lemma smooth_bound (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (D : W n) (f : W n → ℝ)
    (hf : ∀ E, 0 ≤ f E ∧ f E ≤ 1) : 0 ≤ smooth τ D f ∧ smooth τ D f ≤ 1 := by
  constructor
  · simpa only [smooth_const] using smooth_mono hτ hτ' D (f := fun _ => 0) (fun E => (hf E).1)
  · simpa only [smooth_const] using smooth_mono hτ hτ' D (g := fun _ => 1) (fun E => (hf E).2)

def joinBit (d : Bool) (D : W n) : W (n+1) := Fin.cons d D

lemma sum_joinBit (f : W (n+1) → ℝ) :
    ∑ E, f E = ∑ b : Bool, ∑ X : W n, f (joinBit b X) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) f, Fintype.sum_prod_type]
  rfl

lemma noiseWt_joinBit (τ : ℝ) (d e : Bool) (D E : W n) :
    noiseWt τ (joinBit d D) (joinBit e E) = bitProb τ d e * noiseWt τ D E := by
  unfold noiseWt
  rw [Fin.prod_univ_succ]
  simp only [joinBit, Fin.cons_zero, Fin.cons_succ]

lemma smooth_joinBit (τ : ℝ) (d : Bool) (D : W n) (f : W (n+1) → ℝ) :
    smooth τ (joinBit d D) f =
    (1-τ) * smooth τ D (fun E => f (joinBit d E)) +
    τ * smooth τ D (fun E => f (joinBit (!d) E)) := by
  unfold smooth
  rw [sum_joinBit, Fintype.sum_bool]
  simp only [noiseWt_joinBit, Finset.mul_sum, mul_assoc]
  cases d <;> simp [bitProb, add_comm]

lemma flip_joinBit_zero (d : Bool) (D : W n) :
    flip (joinBit d D) 0 = joinBit (!d) D := by
  simp only [flip, joinBit, Fin.cons_zero, Fin.update_cons_zero]

lemma flip_joinBit_succ (d : Bool) (D : W n) (i : Fin n) :
    flip (joinBit d D) i.succ = joinBit d (flip D i) := by
  simp only [flip, joinBit, Fin.cons_succ, Fin.cons_update]

private lemma variance_rec (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) (D : W n) (f : W n → ℝ) :
    τ*(1-τ) * ∑ i, (smooth τ D f - smooth τ (flip D i) f)^2 ≤
    smooth τ D (fun E => (f E)^2) - (smooth τ D f)^2 := by
  induction n with
  | zero =>
    have hu : ∀ g : W 0 → ℝ, smooth τ D g = g D := by
      intro g
      rw [show g = (fun _ => g D) from funext (fun X => congrArg g (Subsingleton.elim X D))]
      simp
    rw [hu, hu]
    simp
  | succ n ih =>
    obtain ⟨d,T,rfl⟩ : ∃ d : Bool, ∃ T : W n, D = joinBit d T :=
      ⟨D 0, Fin.tail D, (Fin.cons_self_tail D).symm⟩
    let u := fun E : W n => f (joinBit d E)
    let v := fun E : W n => f (joinBit (!d) E)
    have hv : 0 ≤ 1-τ := by linarith
    have hscale := mul_nonneg hτ hv
    have htail :
        (∑ i : Fin n, (smooth τ (joinBit d T) f - smooth τ (flip (joinBit d T) i.succ) f)^2) ≤
        (1-τ) * ∑ i, (smooth τ T u - smooth τ (flip T i) u)^2 +
        τ * ∑ i, (smooth τ T v - smooth τ (flip T i) v)^2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [flip_joinBit_succ, smooth_joinBit, smooth_joinBit]
      change ((1-τ) * smooth τ T u + τ * smooth τ T v -
        ((1-τ) * smooth τ (flip T i) u + τ * smooth τ (flip T i) v))^2 ≤ _
      linear_combination mul_nonneg hscale (sq_nonneg
        ((smooth τ T u - smooth τ (flip T i) u) - (smooth τ T v - smooth τ (flip T i) v)))
    have hhead :
        (smooth τ (joinBit d T) f - smooth τ (flip (joinBit d T) 0) f)^2 ≤
        (smooth τ T u - smooth τ T v)^2 := by
      rw [flip_joinBit_zero, smooth_joinBit, smooth_joinBit, Bool.not_not]
      change ((1-τ) * smooth τ T u + τ * smooth τ T v -
        ((1-τ) * smooth τ T v + τ * smooth τ T u))^2 ≤ _
      linear_combination 4 * mul_nonneg hscale (sq_nonneg (smooth τ T u - smooth τ T v))
    rw [Fin.sum_univ_succ, smooth_joinBit τ d T (fun E => (f E)^2), smooth_joinBit τ d T f]
    have hside := mul_le_mul_of_nonneg_left (add_le_add hhead htail) hscale
    rw [smooth_joinBit τ d T f] at hside
    dsimp [u,v] at hside
    linear_combination hside + (1-τ) * ih T u + τ * ih T v

lemma smooth_variation (hτ : 0 < τ) (hτ' : τ < 1) (D : W n) (f : W n → ℝ)
    (hf : ∀ E, 0 ≤ f E ∧ f E ≤ 1) :
    ∑ t, (smooth τ D f - smooth τ (flip D t) f)^2 ≤ 1 / (τ*(1-τ)) := by
  have h := variance_rec hτ.le hτ'.le D f
  have hm := smooth_mono hτ.le hτ'.le D (f := fun E => (f E)^2) (g := fun _ => 1)
    (fun E => by nlinarith [(hf E).1, (hf E).2])
  rw [smooth_const] at hm
  rw [le_div_iff₀ (mul_pos hτ (sub_pos.mpr hτ')), mul_comm]
  exact h.trans ((sub_le_self _ (sq_nonneg _)).trans hm)

end
end UAM
