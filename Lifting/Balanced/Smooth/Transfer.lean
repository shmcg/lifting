module

public import Lifting.Balanced.Smooth.Tensor
public import Lifting.Balanced.Smooth.Local

@[expose] public section

/-!
# Conditional transfer for the random switch

Fix the final symbol y. The earlier alphabet is Option X, with none standing
for y and some x for an earlier X-tag. The measure w is the law of X given y.
A flag row of a centered frame is stored without a square root, placing the
corresponding probability in the squared norm instead. For a final X-tag the
same formulas apply with p=0, q=1 and w a point mass at x.

Strict and nonstrict cutoffs are both covered by the terminal theorem
`conditional_transfer`, which applies to any subset of the retained rows.
-/

noncomputable section
namespace SmoothLift.Transfer
open Finset Real Local Tensor

variable {X : Type*} [Fintype X]

/-- Disjoint tag mixture, p is the probability of the Y tag. -/
def mix (w : X → ℝ) (p : ℝ) : Option X → ℝ
  | none => p
  | some x => (1-p) * w x

omit [Fintype X] in
lemma mix_nonneg {w : X → ℝ} {p : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hp : 0 ≤ p) (hp' : p ≤ 1) (x : Option X) :
    0 ≤ mix w p x := by
  cases x with
  | none => exact hp
  | some x => exact mul_nonneg (sub_nonneg.mpr hp') (hw x)

def average (w : X → ℝ) (f : X → ℝ) := ∑ x, w x * f x

def variance (w : X → ℝ) (f : X → ℝ) :=
  ∑ x, w x * (f x - average w f)^2

lemma average_mix (w : X → ℝ) (p : ℝ) (f : Option X → ℝ) :
    average (mix w p) f = mean p (average w (fun x => f (some x))) (f none) := by
  simp [average, mean, Fintype.sum_option, mix, Finset.mul_sum, mul_assoc]

lemma moment (w : X → ℝ) (hw : ∑ x, w x = 1) (f : X → ℝ) (a : ℝ) :
    ∑ x, w x * (f x - a)^2 = variance w f + (average w f - a)^2 := by
  have form (b : ℝ) :
      ∑ x, w x * (f x - b)^2 =
        (∑ x, w x * (f x)^2) - 2 * (average w f) * b + b^2 := by
    calc
      _ = ∑ x, (w x * (f x)^2 - 2 * (w x * f x) * b + w x * b^2) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hw, one_mul]
        rfl
  unfold variance
  rw [form, form (average w f)]
  ring

lemma mixed_moment (w : X → ℝ) (hw : ∑ x, w x = 1)
    (p : ℝ) (f : Option X → ℝ) (a : ℝ) :
    ∑ x, mix w p x * (f x - a)^2 =
      p * (f none - a)^2 + (1-p) *
      (variance w (fun x => f (some x)) + (average w (fun x => f (some x)) - a)^2) := by
  rw [Fintype.sum_option, ← moment w hw]
  simp [mix, Finset.mul_sum, mul_assoc]

lemma mixed_variance (w : X → ℝ) (hw : ∑ x, w x = 1)
    (p : ℝ) (f : Option X → ℝ) :
    variance (mix w p) f = varMix p (average w (fun x => f (some x)))
      (variance w (fun x => f (some x))) (f none) := by
  unfold variance
  rw [mixed_moment w hw, average_mix, flag_energy]
  rfl

abbrev Row (X : Type*) := Option (Option X)

/-- The unconditional mean row has weight 1. The centered rows have the
probabilities of the corresponding sampled symbols. -/
def rowWeight (w : X → ℝ) (p : ℝ) : Row X → ℝ
  | none => 1
  | some x => mix w p x

def mark : Row X → ℝ
  | none => 0
  | some _ => 1

def stage (w : X → ℝ) (p : ℝ) (f : Option X → ℝ) : Row X → ℝ
  | none => average (mix w p) f
  | some x => f x - average (mix w p) f

/-- A first flag can occur only while conditioning on a Y-tag. -/
def afterFirst (w : X → ℝ) (p : ℝ) (f : Option X → ℝ) (i : Row X) :
    Option X → ℝ
  | none => stage w p f i
  | some x => match i with
    | none => f (some x)
    | some _ => 0

lemma row_energy (w : X → ℝ) (hw : ∑ x, w x = 1) (p t : ℝ)
    (f : Option X → ℝ) :
    ∑ j, (rowWeight w p j * exp (t * mark j)) * (stage w p f j)^2 =
       (mean p (average w (fun x => f (some x))) (f none))^2 +
       exp t * varMix p (average w (fun x => f (some x)))
         (variance w (fun x => f (some x))) (f none) := by
  rw [← mixed_variance w hw, ← average_mix, Fintype.sum_option]
  simp only [stage, rowWeight, mark, mul_zero, mul_one, Real.exp_zero, one_mul]
  congr 1
  unfold variance
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

def outWeight (w : X → ℝ) (p q : ℝ) (y : Row X × Row X) :=
  rowWeight w p y.1 * rowWeight w q y.2

def evaluate (w : X → ℝ) (p q : ℝ) (f : Option X → ℝ) (y : Row X × Row X) :=
  stage w q (afterFirst w p f y.1) y.2

lemma weighted_sum (w : X → ℝ) (hw : ∑ x, w x = 1) (p q s t : ℝ)
    (f : Option X → ℝ) :
    (∑ y : Row X × Row X, (outWeight w p q y * exp (-s * mark y.1 + t * mark y.2))
      * (evaluate w p q f y)^2) =
    weighted p q (average w (fun x => f (some x))) (variance w (fun x => f (some x)))
      (f none) s t := by
  let G := fun i => afterFirst w p f i
  let R := fun i => ∑ j, (rowWeight w q j * exp (t * mark j)) * (stage w q (G i) j)^2
  have h0 : R none =
       (mean q (average w (fun x => f (some x))) (average (mix w p) f))^2 +
       exp t * varMix q (average w (fun x => f (some x)))
         (variance w (fun x => f (some x))) (average (mix w p) f) :=
    row_energy w hw q t (G none)
  have h1 (x : Option X) : R (some x) =
      (q + exp t * (1-q)) * (q * (f x - average (mix w p) f)^2) := by
    unfold R
    rw [row_energy w hw]
    simp [G, afterFirst, stage, mean, varMix, variance, average]
    ring
  calc
    _ = ∑ i, (rowWeight w p i * exp (-s * mark i)) * R i := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold R
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [outWeight, evaluate, G, Real.exp_add]
      ring
    _ = _ := by
      rw [Fintype.sum_option, h0]
      simp only [rowWeight, mark, mul_zero, Real.exp_zero, mul_one, one_mul, h1]
      unfold weighted
      rw [← average_mix, ← mixed_variance w hw]
      congr 1
      unfold variance
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring

lemma average_linear {I : Type*} [Fintype I] (w : X → ℝ) (v : I → X → ℝ) (f : I → ℝ) :
    average w (fun z => ∑ i, v i z * f i) = ∑ i, average w (v i) * f i := by
  simp only [average, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma stage_linear {I : Type*} [Fintype I] (w : X → ℝ) (p : ℝ)
    (v : I → Option X → ℝ) (f : I → ℝ) (j : Row X) :
    stage w p (fun z => ∑ i, v i z * f i) j = ∑ i, stage w p (v i) j * f i := by
  cases j with
  | none => exact average_linear _ v f
  | some a =>
    simp only [stage, sub_mul, Finset.sum_sub_distrib]
    rw [average_linear (mix w p) v f]

lemma after_linear {I : Type*} [Fintype I] (w : X → ℝ) (p : ℝ)
    (v : I → Option X → ℝ) (f : I → ℝ) (j : Row X) :
    afterFirst w p (fun z => ∑ i, v i z * f i) j =
      fun z => ∑ i, afterFirst w p (v i) j z * f i := by
  funext z
  cases z with
  | none => exact stage_linear w p v f j
  | some x => cases j <;> simp [afterFirst]

open scoped Classical in
def mat (w : X → ℝ) (p q : ℝ) (y : Row X × Row X) (x : Option X) :=
  evaluate w p q (fun a => if x = a then 1 else 0) y

lemma mat_eval (w : X → ℝ) (p q : ℝ) (y : Row X × Row X) (f : Option X → ℝ) :
    (∑ x, mat w p q y x * f x) = evaluate w p q f y := by
  classical
  let v := fun x (a : Option X) => if x = a then (1 : ℝ) else 0
  have h : (fun a => ∑ x, v x a * f x) = f := by ext a; simp [v]
  have mul := stage_linear w q (fun x => afterFirst w p (v x) y.1) f y.2
  rw [← after_linear, h] at mul
  exact mul.symm

lemma local_bound (w : X → ℝ) (hw : ∑ x, w x = 1) (hw0 : ∀ x, 0 ≤ w x)
    {p q ε u : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (hq : 0 < q) (hq' : q ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1/8) (hu : 0 < u)
    (hr : (1-q)/(q*(1-p)) + (1-q) ≤ u) (f : Option X → ℝ) :
    (∑ z : Row X × Row X, (outWeight w p q z *
      exp (-tilt₁ ε u * mark z.1 + tilt₂ ε u * mark z.2)) *
       (∑ x, mat w p q z x * f x)^2) ≤ ∑ x, mix w (q*p) x * (f x)^2 := by
  simp only [mat_eval]
  rw [weighted_sum w hw]
  have h := mixed_moment w hw (q*p) f 0
  simp only [sub_zero] at h
  rw [h]
  exact Local.conditional hp hp' hq hq'
    (sum_nonneg fun x _ => mul_nonneg (hw0 x) (sq_nonneg _)) he he' hu hr

omit [Fintype X] in
lemma row_nonneg (w : X → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (i : Row X) :
    0 ≤ rowWeight w p i := by
  cases i with
  | none => exact zero_le_one
  | some x => exact mix_nonneg hw0 hp hp' x

/-- The scalar quadratic form of the full conditional transfer estimate (1).
Take p=a/b and q=b/c in the Y case. The X case has no randomness and
can be represented by a point mass w with p=0 and q=1. -/
theorem conditional_transfer {n : ℕ} (w : Fin n → X → ℝ)
    (hw : ∀ i, ∑ x, w i x = 1) (hw0 : ∀ i x, 0 ≤ w i x)
    (p q : Fin n → ℝ) {ε u L L' P : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i < 1)
    (hq : ∀ i, 0 < q i) (hq' : ∀ i, q i ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1/8) (hu : 0 < u)
    (hr : ∀ i, (1-q i)/(q i*(1-p i)) + (1-q i) ≤ u)
    (hP : 0 ≤ P) (hL : L ≤ P) (hL' : (1+8*ε)*u*P ≤ L')
    (T : Finset (Fin n → Row X × Row X))
    (hT : ∀ y ∈ T, (∑ i, mark (y i).1) ≤ L ∧ L' ≤ ∑ i, mark (y i).2)
    (f : (Fin n → Option X) → ℝ) :
    (∑ y ∈ T, mass (fun i => outWeight (w i) (p i) (q i)) y *
      (applyWord (fun i => mat (w i) (p i) (q i)) f y)^2) ≤
    exp (-(ε^2)*P*min 1 u) * ∑ x, mass (fun i => mix (w i) (q i*p i)) x * (f x)^2 := by
  have hn (i : Fin n) (x : Option X) : 0 ≤ mix (w i) (q i*p i) x :=
    mix_nonneg (hw0 i) (mul_nonneg (hq i).le (hp i))
      ((mul_le_of_le_one_left (hp i) (hq' i)).trans (hp' i).le) x
  have hm (i : Fin n) (z : Row X × Row X) : 0 ≤ outWeight (w i) (p i) (q i) z :=
    mul_nonneg (row_nonneg _ (hw0 i) (hp i) (hp' i).le z.1)
      (row_nonneg _ (hw0 i) (hq i).le (hq' i) z.2)
  obtain ⟨hs, _, ht, _⟩ := tilt_bounds he hu
  refine le_trans (two_counter (X := Option X) (Y := Row X × Row X) (n := n)
    (fun i => mix (w i) (q i*p i)) (fun i => outWeight (w i) (p i) (q i))
    (fun _ z => mark z.1) (fun _ z => mark z.2)
    (fun i => mat (w i) (p i) (q i)) (L := L) (L' := L')
    hn hm hs.le ht.le (fun i => local_bound _ (hw i) (hw0 i)
      (hp i) (hp' i) (hq i) (hq' i) he he' hu (hr i)) T hT f) ?_
  exact mul_le_mul_of_nonneg_right (tilt_cutoff he he' hu hP hL hL')
    (sum_nonneg fun x _ => mul_nonneg (mass_nonneg hn x) (sq_nonneg _))

end SmoothLift.Transfer
