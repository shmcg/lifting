module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Tensorization of weighted flag estimates

The output symbols encode both flags (or one flag and a degree indicator)
and arbitrary finite frame row labels. Matrices and weights may vary with
the coordinate. The joint input is unrestricted, even when some symbols have
zero mass.
-/

open Finset
namespace SmoothLift.Tensor
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}

def mass (p : Fin n → X → ℝ) (x : Fin n → X) : ℝ :=
  ∏ i, p i (x i)

def applyWord (A : Fin n → Y → X → ℝ) (f : (Fin n → X) → ℝ)
    (y : Fin n → Y) : ℝ :=
  ∑ x, (∏ i, A i (y i) (x i)) * f x

private theorem sum_cons (f : (Fin (n+1) → X) → ℝ) :
    ∑ x, f x = ∑ a : X, ∑ u : Fin n → X, f (Fin.cons a u) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => X)) f,
    Fintype.sum_prod_type]
  rfl

omit [Fintype X] in
private theorem mass_cons (p : Fin (n+1) → X → ℝ) (a : X) (x : Fin n → X) :
    mass p (Fin.cons a x) = p 0 a * mass (fun i : Fin n => p i.succ) x := by
  simp [mass, Fin.prod_univ_succ]

omit [Fintype X] in
theorem mass_nonneg {p : Fin n → X → ℝ} (hp : ∀ i a, 0 ≤ p i a) (x : Fin n → X) :
    0 ≤ mass p x :=
  Finset.prod_nonneg (fun i _ => hp i (x i))

omit [Fintype Y] in
private theorem apply_cons (A : Fin (n+1) → Y → X → ℝ) (f : (Fin (n+1) → X) → ℝ)
    (b : Y) (y : Fin n → Y) :
    applyWord A f (Fin.cons b y) =
      ∑ a, A 0 b a * applyWord (fun i : Fin n => A i.succ)
        (fun x => f (Fin.cons a x)) y := by
  unfold applyWord
  rw [sum_cons]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]

/-- A family of one-coordinate squared norm contractions tensorizes. -/
theorem product_contraction (p : Fin n → X → ℝ) (q : Fin n → Y → ℝ)
    (A : Fin n → Y → X → ℝ) (hp : ∀ i x, 0 ≤ p i x) (hq : ∀ i y, 0 ≤ q i y)
    (hc : ∀ i (u : X → ℝ), (∑ b, q i b * (∑ a, A i b a * u a)^2)
      ≤ ∑ a, p i a * (u a)^2)
    (f : (Fin n → X) → ℝ) :
    (∑ y, mass q y * (applyWord A f y)^2) ≤ ∑ x, mass p x * (f x)^2 := by
  induction n with
  | zero => simp [mass, applyWord]
  | succ n ih =>
    let p' := fun i : Fin n => p i.succ
    let q' := fun i : Fin n => q i.succ
    let A' := fun i : Fin n => A i.succ
    let f' := fun a (x : Fin n → X) => f (Fin.cons a x)
    let U := fun y a => applyWord A' (f' a) y
    calc
      _ = ∑ y, mass q' y * (∑ b, q 0 b * (∑ a, A 0 b a * U y a)^2) := by
        rw [sum_cons, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mass_cons, apply_cons, mul_comm (q 0 b), mul_assoc]
      _ ≤ ∑ y, mass q' y * (∑ a, p 0 a * (U y a)^2) := by
        exact Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hc 0 (U y))
            (mass_nonneg (fun i x => hq i.succ x) y)
      _ = ∑ a, p 0 a * (∑ y, mass q' y * (U y a)^2) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
        exact mul_left_comm _ _ _
      _ ≤ ∑ a, p 0 a * (∑ x, mass p' x * (f' a x)^2) := by
        exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (ih p' q' A' (fun i => hp i.succ) (fun i => hq i.succ)
            (fun i => hc i.succ) (f' a)) (hp 0 a)
      _ = _ := by
        rw [sum_cons (fun x => mass p x * (f x)^2)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mass_cons, mul_assoc]

/-- Additive statistic on words, e.g. the number of first flags. -/
def total (flag : Fin n → Y → ℝ) (y : Fin n → Y) : ℝ :=
  ∑ i, flag i (y i)

omit [Fintype Y] in
private theorem tilt_mass (q a b : Fin n → Y → ℝ) (s t : ℝ) (y : Fin n → Y) :
    mass (fun i z => q i z * Real.exp (-s * a i z + t * b i z)) y =
    mass q y * Real.exp (-s * total a y + t * total b y) := by
  unfold mass total
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]

/-- Truncate in either or both counters after tensorization. The hypothesis is
only a *one-coordinate* scalar inequality. The input f need not factor. -/
theorem two_counter (p : Fin n → X → ℝ) (q a b : Fin n → Y → ℝ)
    (A : Fin n → Y → X → ℝ) {s t L L' : ℝ}
    (hp : ∀ i x, 0 ≤ p i x) (hq : ∀ i y, 0 ≤ q i y)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hc : ∀ i (u : X → ℝ),
      (∑ z, (q i z * Real.exp (-s * a i z + t * b i z)) * (∑ x, A i z x * u x)^2)
       ≤ ∑ x, p i x * (u x)^2)
    (T : Finset (Fin n → Y)) (hT : ∀ y ∈ T, total a y ≤ L ∧ L' ≤ total b y)
    (f : (Fin n → X) → ℝ) :
    (∑ y ∈ T, mass q y * (applyWord A f y)^2) ≤
      Real.exp (s * L - t * L') * ∑ x, mass p x * (f x)^2 := by
  let w := fun i z => q i z * Real.exp (-s * a i z + t * b i z)
  have hw : ∀ i z, 0 ≤ w i z :=
    fun i z => mul_nonneg (hq i z) (Real.exp_pos _).le
  calc
    _ ≤ Real.exp (s * L - t * L') * ∑ y ∈ T, mass w y * (applyWord A f y)^2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      obtain ⟨h₁,h₂⟩ := hT y hy
      have h : 1 ≤ Real.exp (s * L - t * L') * Real.exp (-s * total a y + t * total b y) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        linarith only [mul_le_mul_of_nonneg_left h₁ hs, mul_le_mul_of_nonneg_left h₂ ht]
      unfold w
      rw [tilt_mass]
      calc
        _ ≤ (Real.exp (s * L - t * L') * Real.exp (-s * total a y + t * total b y))
            * (mass q y * (applyWord A f y)^2) :=
          le_mul_of_one_le_left (mul_nonneg (mass_nonneg hq _) (sq_nonneg _)) h
        _ = _ := by ring
    _ ≤ Real.exp (s * L - t * L') * ∑ y, mass w y * (applyWord A f y)^2 := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        (fun y _ _ => mul_nonneg (mass_nonneg hw y) (sq_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (product_contraction p w A hp hw hc f) (Real.exp_pos _).le

end

end SmoothLift.Tensor
