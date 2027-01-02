import Lifting.Strengthening.CliqueMoment
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A clique occupies one vertex of each four-vertex block. A common LP is
given with affine Farkas certificates. Coordinates are on the affine space
cut out by any free equations. The inequality functions are nonnegative
slacks, and the same point represents a cut for all clique choices. -/
noncomputable section
namespace CliqueLP
open Finset Balanced
open scoped BigOperators Classical

abbrev V := Bool × Bool
abbrev Choice (n : ℕ) := Fin n → V
abbrev Cut (n : ℕ) := Fin n → V → Bool

variable {n m : ℕ} {a : ℝ}

def selected (x : Choice n) (y : Cut n) : Word n := fun i => y i (x i)

/-- Cut value k(n−k), written using the sum of selected signs. -/
def value (x : Choice n) (y : Cut n) : ℝ :=
  ((n:ℝ)^2 - (∑ i, sgn (selected x y i))^2) / 4

/-- The parity correction gives ⌊n²/4⌋ for the integral optimum. -/
def cap (n : ℕ) (a : ℝ) : ℝ := ((n:ℝ)^2 - ↑(n%2)) / 4 + a

def slack (a : ℝ) (z : Word n) : ℝ :=
  (∑ i, sgn (z i))^2 - ↑(n%2) + 4*a

theorem slack_eq (x : Choice n) (y : Cut n) :
    slack a (selected x y) = 4 * (cap n a - value x y) := by
  unfold slack cap value
  ring

def IsAffine {r : ℕ} (f : (Fin r → ℝ) → ℝ) : Prop :=
  ∃ (b : ℝ) (w : Fin r → ℝ), ∀ t, f t = b + ∑ i, w i * t i

structure LP (n : ℕ) (a : ℝ) (m : ℕ) where
  dim : ℕ
  row : Fin m → (Fin dim → ℝ) → ℝ
  objective : Choice n → (Fin dim → ℝ) → ℝ
  affineRow : ∀ i, IsAffine (row i)
  affineObjective : ∀ x, IsAffine (objective x)
  point : Cut n → Fin dim → ℝ
  feasible : ∀ i y, 0 ≤ row i (point y)
  exactValue : ∀ x y, objective x (point y) = value x y
  weight : Choice n → Fin m → ℝ
  constant : Choice n → ℝ
  weight_nonneg : ∀ x i, 0 ≤ weight x i
  constant_nonneg : ∀ x, 0 ≤ constant x
  certificate : ∀ x t, cap n a - objective x t =
    constant x + ∑ i, weight x i * row i t

theorem LP.valid (P : LP n a m) (x : Choice n) (t : Fin P.dim → ℝ)
    (ht : ∀ i, 0 ≤ P.row i t) : P.objective x t ≤ cap n a := by
  rw [← sub_nonneg, P.certificate]
  exact add_nonneg (P.constant_nonneg x)
    (sum_nonneg fun i _ => mul_nonneg (P.weight_nonneg x i) (ht i))

theorem LP.factors (P : LP n a m) (x : Choice n) (y : Cut n) :
    slack a (selected x y) =
    4 * P.constant x + ∑ i, (4 * P.weight x i) * P.row i (P.point y) := by
  rw [slack_eq, ← P.exactValue, P.certificate, mul_add, mul_sum]
  simp only [mul_assoc]

/-- A decomposition of the slack constructs one common LP on an orthant. -/
theorem ofFactors {I : Type} [Fintype I] (A : Choice n → I → ℝ)
    (B : I → Cut n → ℝ) (c : ℝ)
    (hA : ∀ x i, 0 ≤ A x i) (hB : ∀ i y, 0 ≤ B i y) (hc : 0 ≤ c)
    (h : ∀ x y, slack a (selected x y) = c + ∑ i, A x i * B i y) :
    Nonempty (LP n a (Fintype.card I)) := by
  let e := (Fintype.equivFin I).symm
  refine ⟨{
    dim := Fintype.card I
    row := fun i t => t i
    objective := fun x t => cap n a - (c/4 + ∑ i, (A x (e i)/4) * t i)
    affineRow := ?_
    affineObjective := ?_
    point := fun y i => B (e i) y
    feasible := fun i y => hB _ _
    exactValue := ?_
    weight := fun x i => A x (e i)/4
    constant := fun _ => c/4
    weight_nonneg := fun x i => div_nonneg (hA _ _) (by norm_num)
    constant_nonneg := fun _ => div_nonneg hc (by norm_num)
    certificate := ?_ }⟩
  · intro i
    refine ⟨0, fun j => if j = i then 1 else 0, ?_⟩
    intro t
    simp
  · intro x
    refine ⟨cap n a - c/4, fun i => -(A x (e i)/4), ?_⟩
    intro t
    simp only [neg_mul, sum_neg_distrib]
    ring
  · intro x y
    have he := h x y
    rw [slack_eq, ← Equiv.sum_comp e (fun i => A x i * B i y)] at he
    simp only [div_mul_eq_mul_div, ← sum_div]
    linarith
  · intro x t
    ring

lemma sum_signs (z : Word n) :
    (∑ i, sgn (z i)) = (n:ℝ) - 2 * ↑(univ.filter (fun i => z i = true)).card := by
  have e (i : Fin n) : sgn (z i) = 1 - 2 * (if z i = true then 1 else 0) := by
    cases h : z i <;> norm_num [sgn]
  simp only [e, sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

lemma slack_nonneg (ha : 0 ≤ a) (z : Word n) : 0 ≤ slack a z := by
  rw [slack,sum_signs]
  let k := (univ.filter (fun i => z i = true)).card
  have h : ↑(n % 2) ≤ ((n:ℝ) - 2 * k)^2 := by
    by_cases hn : n%2 = 0
    · rw [hn,Nat.cast_zero]; exact sq_nonneg _
    have ht : n%2 = 1 := by omega
    rw [ht,Nat.cast_one]
    rcases (show n+1 ≤ 2*k ∨ 2*k+1 ≤ n by omega) with h|h
    · have hx : (n:ℝ)+1 ≤ 2*k := by exact_mod_cast h
      nlinarith [sq_nonneg ((n:ℝ)-2*k+1)]
    · have hx : 2*(k:ℝ)+1 ≤ n := by exact_mod_cast h
      nlinarith [sq_nonneg ((n:ℝ)-2*k-1)]
  exact add_nonneg (sub_nonneg.mpr h) (by positivity)

lemma slack_le (a : ℝ) (z : Word n) : slack a z ≤ (n:ℝ)^2 + 4*a := by
  have hb : |∑ i, sgn (z i)| ≤ (n:ℝ) := by
    have hh (i : Fin n) : |sgn (z i)| = 1 := by cases h : z i <;> simp [sgn]
    simpa [hh] using abs_sum_le_sum_abs (fun i => sgn (z i)) univ
  unfold slack
  exact add_le_add_left ((sub_le_self _ (Nat.cast_nonneg _)).trans
    (by simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2)) _


/-- With one distinguished vertex in each block, differences of cut columns
produce an n by n diagonal minor, for every additive error. -/
theorem LP.linear (P : LP n a m) (hn : 3 ≤ n) : n ≤ m := by
  let x (i : Fin n) : Choice n := fun j => (decide (j = i), false)
  let y (j : Fin n) : Cut n := fun i v => decide (i = j) && v.1
  let y₀ : Cut n := fun _ _ => false
  have sel (i j t : Fin n) : selected (x i) (y j) t = true ↔ t = j ∧ t = i := by
    simp [selected,x,y]
  have D (i j : Fin n) :
      slack a (selected (x i) y₀) - slack a (selected (x i) (y j)) =
      if i = j then 4*((n:ℝ)-1) else 0 := by
    have he : univ.filter (fun t => selected (x i) y₀ t = true) = ∅ := by
      ext t; simp [selected,y₀]
    simp only [slack, sum_signs,he,card_empty,Nat.cast_zero]
    by_cases h : i = j
    · subst j
      have e : univ.filter (fun t => selected (x i) (y i) t = true) = {i} := by
        ext t; simp [sel]
      rw [e,card_singleton,Nat.cast_one,ite_eq_left rfl]
      ring
    · have e : univ.filter (fun t => selected (x i) (y j) t = true) = ∅ := by
        ext t; simp [sel]; exact fun h₁ h₂ => h (h₂.symm.trans h₁)
      rw [e,card_empty,Nat.cast_zero,ite_eq_right h]
      ring
  let U : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i t => 4 * P.weight (x i) t
  let W : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun t j =>
    (P.row t (P.point y₀) - P.row t (P.point (y j))) / (4*((n:ℝ)-1))
  have hpos : 0 < 4*((n:ℝ)-1) := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have E : U * W = 1 := by
    ext i j
    simp only [Matrix.mul_apply,U,W,Matrix.of_apply,← mul_div_assoc,
      ← sum_div,mul_sub,sum_sub_distrib,Matrix.one_apply]
    have h := D i j
    rw [P.factors,P.factors,add_sub_add_left_eq_sub] at h
    rw [h]
    rw [← mul_sub]
    split <;> simp [hpos.ne']
  have hr := (Matrix.rank_mul_le_left U W).trans (Matrix.rank_le_card_width U)
  simpa [E] using hr

def u (n : ℕ) (a : ℝ) := (n:ℝ)^2 / (n+a)

end CliqueLP
