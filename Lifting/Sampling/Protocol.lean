import Lifting.Sampling.State

/-!
# Sampling and real amplitudes

A complex protocol of cost q has a real amplitude of rank at most 2·2^q
with the same output law. Conversely, an amplitude of rank at most 2^q
can be prepared by sending a single compressed register of q qubits.
-/
noncomputable section
namespace Arbitrary.Sampling
open Finset
open scoped Matrix

variable {X Y I J : Type} [Fintype I] [Fintype J] [DecidableEq X] [DecidableEq Y]
  {q : ℕ} {P : X → Y → ℝ}

/-- Standard basis measurement followed by local deterministic output maps. -/
def complexMeasure (D : Matrix I J ℂ) (x : I → X) (y : J → Y) (a : X) (b : Y) : ℝ :=
  ∑ i, ∑ j, if x i = a ∧ y j = b then Complex.normSq (D i j) else 0

/-- No inputs or shared resources. Local basis labels may contain private information. -/
def CanSample (q : ℕ) (P : X → Y → ℝ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (D : Matrix I J ℂ)
    (x : I → X) (y : J → Y), Prepared q D ∧ P = complexMeasure D x y

/-- Retain the real/imaginary flag as an extra private bit for Alice. -/
def realify (D : Matrix I J ℂ) : Matrix (Bool × I) J ℝ :=
  Matrix.of fun p j => if p.1 then (D p.2 j).re else (D p.2 j).im

theorem Prepared.rank_realify {D : Matrix I J ℂ} (h : Prepared q D) :
    (realify D).rank ≤ 2 * 2^q := by
  obtain ⟨R, _, A, B, hr, he⟩ := h.factor
  let L : Matrix (Bool × I) (Bool × R) ℝ := Matrix.of fun i r =>
    if i.1 then (if r.1 then (A i.2 r.2).re else -(A i.2 r.2).im)
    else (if r.1 then (A i.2 r.2).im else (A i.2 r.2).re)
  let N : Matrix (Bool × R) J ℝ := Matrix.of fun r j =>
    if r.1 then (B j r.2).re else (B j r.2).im
  have hn : realify D = L * N := by
    ext ⟨b, i⟩ j
    cases b <;> simp [realify, Matrix.mul_apply, L, N, Fintype.sum_prod_type,
      he, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      sum_add_distrib, sub_eq_add_neg, add_comm]
  rw [hn]
  apply (Matrix.rank_mul_le_left L N).trans
  apply L.rank_le_card_width.trans
  rw [Fintype.card_prod, Fintype.card_bool]
  exact Nat.mul_le_mul_left _ hr

theorem CanSample.amplitude (h : CanSample q P) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (D : Matrix I J ℝ)
        (x : I → X) (y : J → Y),
      D.rank ≤ 2 * 2^q ∧ (∑ i, ∑ j, D i j ^ 2) = 1 ∧ P = measure D x y := by
  obtain ⟨I, J, _, _, D, x, y, hp, rfl⟩ := h
  refine ⟨Bool × I, J, inferInstance, inferInstance, realify D, fun p => x p.2, y,
    hp.rank_realify, ?_, ?_⟩
  · rw [← hp.normalized]
    simp [realify, Fintype.sum_prod_type, Complex.normSq_apply, sq,
      sum_add_distrib]
  · funext a b
    simp only [complexMeasure, measure, realify, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.of_apply, ite_true, Bool.false_eq_true, ite_false, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split <;> simp [Complex.normSq_apply, sq]

theorem CanSample.nonneg (h : CanSample q P) (a : X) (b : Y) : 0 ≤ P a b := by
  obtain ⟨I, J, _, _, D, x, y, _, _, rfl⟩ := h.amplitude
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl

theorem CanSample.total [Fintype X] [Fintype Y] (h : CanSample q P) :
    (∑ a, ∑ b, P a b) = 1 := by
  obtain ⟨I, J, _, _, D, x, y, _, hn, rfl⟩ := h.amplitude
  let w := fun (p : X × Y) (r : I × J) =>
    if x r.1 = p.1 ∧ y r.2 = p.2 then D r.1 r.2 ^ 2 else 0
  have hw : (∑ p, ∑ r, w p r) = 1 := by
    rw [sum_comm]
    simp [Fintype.sum_prod_type, w, ite_and, hn]
  simpa only [Fintype.sum_prod_type, w, measure] using hw

private theorem ortho_norm {R : Type} [Fintype R] [DecidableEq R] (V : Matrix J R ℝ)
    (hv : ∀ t s, ∑ j, V j t * V j s = if t = s then 1 else 0) (w : R → ℝ) :
    (∑ j, (∑ t, V j t * w t)^2) = ∑ t, (w t)^2 := by
  have h (j : J) : (∑ t, V j t * w t)^2 =
      ∑ t, ∑ s, (V j t * V j s) * (w t * w s) := by
    rw [sq, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun s _ => mul_mul_mul_comm _ _ _ _
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  simp [← sum_mul, hv, ite_mul, sq]

/-- Decode the transmitted register, with Bob's original trivial register attached. -/
private theorem ortho_iso {R : Type} [Fintype R] [DecidableEq R] (V : Matrix J R ℝ)
    (hv : ∀ t s, ∑ j, V j t * V j s = if t = s then 1 else 0) :
    LocalIso (Matrix.of fun (j : J) (p : R × Unit) => (V j p.1 : ℂ)) := by
  intro v
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, Matrix.of_apply, Complex.normSq_apply,
    Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, ← sq, sum_add_distrib]
  rw [ortho_norm V hv (fun t => (v (t, default)).re),
    ortho_norm V hv (fun t => (v (t, default)).im)]

/-- Alice prepares the compressed amplitude and transmits one register to Bob. -/
theorem canSample_of_amplitude (D : Matrix I J ℝ) (x : I → X) (y : J → Y)
    (hr : D.rank ≤ 2^q) (hn : (∑ i, ∑ j, D i j ^ 2) = 1) :
    CanSample q (measure D x y) := by
  obtain ⟨U, V, he, hv, hu⟩ := orthogonal_factorization D
  let u : I × Fin D.rank → ℂ := fun p => U p.1 p.2
  have hu' : ∑ p, Complex.normSq (u p) = 1 := by
    simp only [Fintype.sum_prod_type, u, Complex.normSq_ofReal, ← sq, hu, hn]
  have h₀ := Prepared.product u (fun _ : Unit => (1 : ℂ)) hu' (by simp)
  have h₁ := h₀.send (c := q) (by simpa using hr)
  have h₂ := h₁.right _ (ortho_iso V hv)
  let A := Matrix.of fun i j => (D i j : ℂ)
  have hp : Prepared q A := by
    rw [Nat.zero_add] at h₂
    convert h₂ using 1
    ext i j
    simp only [A, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type, Fintype.sum_unique, u, mul_one]
    rw [he i j, Complex.ofReal_sum]
    exact sum_congr rfl fun t _ => Complex.ofReal_mul _ _
  refine ⟨I, J, inferInstance, inferInstance, A, x, y, hp, ?_⟩
  funext a b
  simp only [complexMeasure, measure, A, Matrix.of_apply, Complex.normSq_ofReal, sq]

end Arbitrary.Sampling
