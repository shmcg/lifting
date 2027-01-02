module

public import Lifting.FourBit.Selector
public import Lifting.Balanced.Expansion

/-! Positive recovery on the four-bit table. The length-independent
hypothesis Step is the local analytic inequality. The recursion, simultaneous
choice of subcubes, truncation and certificate arguments use only this test. -/
@[expose] public section
noncomputable section
namespace FourBit.Positive
open Finset
open scoped BigOperators

export SOSLift.Gadget (bit flip sample bit_sample)
export Balanced.Positive (lit width1 lit_nn width)

abbrev Side (n : ℕ) := Fin n → Fin 4
abbrev Word (n : ℕ) := Fin n → Bool
abbrev Cube (n : ℕ) := Fin n → Option Bool

abbrev hit {n : ℕ} (a : Cube n) (z : Word n) := Balanced.Positive.cube a z

theorem hit_nn {n} (a : Cube n) (z : Word n) : 0 ≤ hit a z :=
  prod_nonneg fun _ _ => lit_nn _ _

def cons {α : Type} {n} (a : α) (x : Fin n → α) : Fin (n+1) → α :=
  Fin.cons (α := fun _ => α) a x

@[simp] lemma width_cons {n} (a : Option Bool) (t : Cube n) :
    width (cons a t) = width1 a + width t := Balanced.Positive.width_cons a t

@[simp] lemma hit_cons {n} (a : Option Bool) (t : Cube n) (z : Word (n+1)) :
    hit (cons a t) z = lit a (z 0) * hit t (Fin.tail z) := by
  simp [hit, Balanced.Positive.cube, cons, Fin.prod_univ_succ, Fin.tail]

/-- The balanced conditional mean at the first coordinate. -/
def head {n} (M : Side (n+1) → Side (n+1) → ℝ) (b : Bool) (x y : Side n) : ℝ :=
  𝔼 i, 𝔼 j, M (cons i x) (cons j y) * (1 + Balanced.sgn b * SOSLift.selector.g i j)

abbrev prof {n : ℕ} (M : Side n → Side n → ℝ) := Balanced.profile SOSLift.selector M

/-- Each of the eight sampled pairs has mass 1/8 in the signed kernel. -/
theorem head_eq_sample {n} (M : Side (n+1) → Side (n+1) → ℝ) (b : Bool) (x y : Side n) :
    head M b x y =
      (∑ i : Fin 4, ∑ e : Bool, M (cons (sample i b e) x) (cons i y)) / 8 := by
  cases b <;> norm_num [head, Fintype.expect_eq_sum_div_card, Fin.sum_univ_four,
    Fintype.sum_bool, Balanced.sgn, SOSLift.selector, bit, sample, flip] <;> ring

theorem linear {n} {ι : Type} [Fintype ι] (w : ι → ℝ)
    (M : ι → Side n → Side n → ℝ) (z : Word n) :
    prof (fun x y => ∑ j, w j * M j x y) z = ∑ j, w j * prof (M j) z := by
  simp only [prof, Balanced.profile, sum_mul, expect_sum_comm, mul_expect, mul_assoc]

structure Expansion {n : ℕ} (f : Word n → ℝ) (γ C : ℝ) where
  I : Type
  fin : Fintype I
  cube : I → Cube n
  coeff : I → ℝ
  nn : ∀ j, 0 ≤ coeff j
  exact_sum : ∀ z, letI := fin; f z = ∑ j, coeff j * hit (cube j) z
  bound : ∀ z, letI := fin; ∑ j, γ ^ width (cube j) * (coeff j * hit (cube j) z) ≤ C

abbrev SideCost := Balanced.Positive.SideCost (Fin 4)
abbrev Split {n : ℕ} (γ : ℝ) (N : SideCost) (u v : Side (n+1) → ℝ) :=
  Balanced.Positive.WordSplit SOSLift.selector γ N N u v
abbrev Step (γ : ℝ) (N : SideCost) := Balanced.Positive.WordStep SOSLift.selector γ N N

/-- Dimension-free tensorization of the local test on the literal 4×4 gadget. -/
theorem tensorize (γ : ℝ) (hg : 0 ≤ γ) (N : SideCost)
    (base : ∀ u, (∀ x, 0 ≤ u x) → N 0 u = u Fin.elim0) (step : Step γ N)
    (n : ℕ) (u v : Side n → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    Nonempty (Expansion (prof (fun x y => u x * v y)) γ (N n u * N n v)) := by
  have hbase (f : Side 0 → ℝ) (hf : ∀ x, 0 ≤ f x) (x : Side 0) : N 0 f = f x :=
    (base f hf).trans (congrArg f (Subsingleton.elim _ _))
  obtain ⟨E⟩ := Balanced.Positive.tensorize hg hbase hbase step u v hu hv
  exact ⟨⟨E.I, E.fin, E.s, E.c, E.nn, E.eq, E.price⟩⟩

variable {n : ℕ} {f : Word n → ℝ} {γ C : ℝ}

/-- At any output the contribution of terms of width at least d decays
exponentially. No union bound over the words occurs. -/
theorem tail_bound (E : Expansion f γ C) (hg : 1 ≤ γ) (d : ℕ) (z : Word n) :
    letI := E.fin
    γ^d * (∑ j, if d ≤ width (E.cube j) then E.coeff j * hit (E.cube j) z else 0) ≤ C := by
  let := E.fin
  refine le_trans ?_ (E.bound z)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have hp := mul_nonneg (E.nn j) (hit_nn (E.cube j) z)
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg h) hp
  · rw [mul_zero]
    exact mul_nonneg (pow_nonneg (by linarith) _) hp

/-- A sound product at z contributes at most C / γ^d when every
subcube certifying P at z has width at least d. -/
theorem certificate (E : Expansion f γ C) (hg : 1 ≤ γ) (P : Word n → Prop)
    (sound : ∀ z, 0 < f z → P z) (d : ℕ) (z : Word n)
    (hard : ∀ t : Cube n, 0 < hit t z → (∀ w, 0 < hit t w → P w) → d ≤ width t) :
    γ^d * f z ≤ C := by
  let := E.fin
  refine le_trans ?_ (tail_bound E hg d z)
  rw [E.exact_sum z]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
  apply sum_le_sum
  intro j _
  split
  · exact le_rfl
  · rename_i h
    by_contra! hpos
    have h1 := (pos_of_mul_pos_left hpos (hit_nn _ _))
    have h2 := (pos_of_mul_pos_right hpos (E.nn _))
    refine h (hard (E.cube j) h2 ?_)
    intro w hw
    apply sound
    rw [E.exact_sum w]
    exact (mul_pos h1 hw).trans_le
      (single_le_sum (f := fun i => E.coeff i * hit (E.cube i) w)
        (fun i _ => mul_nonneg (E.nn _) (hit_nn _ _)) (mem_univ j))
end FourBit.Positive
