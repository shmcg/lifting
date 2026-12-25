module

public import Lifting.FourBit.Basic

/-! Positive recovery on the four-bit table. The length-independent
hypothesis Step is the local analytic inequality. The recursion, simultaneous
choice of subcubes, truncation and certificate arguments use only this test. -/
@[expose] public section
noncomputable section
namespace FourBit.Positive
open Finset

/-- The four columns read the first sign, second sign, negative second sign,
and negative first sign of a row, respectively. -/
def bit (x : Fin 4) (b : Fin 4) : Bool :=
  if x = 0 then decide (b = 0 ∨ b = 1)
  else if x = 1 then decide (b = 0 ∨ b = 2)
  else if x = 2 then decide (b = 1 ∨ b = 3)
  else decide (b = 2 ∨ b = 3)

def flip (b : Fin 4) : Fin 4 := ⟨3 - b.val, by omega⟩

/-- Choose a row on the fiber over z, using a fair bit e. -/
def sample (b : Fin 4) (z e : Bool) : Fin 4 :=
  let c := if z then b else flip b
  if c = 0 then (if e then 1 else 0)
  else if c = 1 then (if e then 2 else 0)
  else if c = 2 then (if e then 3 else 1)
  else if e then 3 else 2

theorem bit_sample (b : Fin 4) (z e : Bool) : bit (sample b z e) b = z := by
  fin_cases b <;> cases z <;> cases e <;> decide

abbrev Side (n : ℕ) := Fin n → Fin 4
abbrev Word (n : ℕ) := Fin n → Bool
abbrev Cube (n : ℕ) := Fin n → Option Bool

def lit (a : Option Bool) (b : Bool) : ℝ :=
  if a = none ∨ a = some b then 1 else 0

def width1 (a : Option Bool) : ℕ := if a = none then 0 else 1

def width : ∀ {n : ℕ}, Cube n → ℕ
  | 0, _ => 0
  | _+1, a => width1 (a 0) + width (Fin.tail a)

def hit : ∀ {n : ℕ}, Cube n → Word n → ℝ
  | 0, _, _ => 1
  | _+1, a, z => lit (a 0) (z 0) * hit (Fin.tail a) (Fin.tail z)

theorem lit_nn (a : Option Bool) (b : Bool) : 0 ≤ lit a b := by unfold lit; split <;> simp

theorem hit_nn {n} (a : Cube n) (z : Word n) : 0 ≤ hit a z := by
  induction n with
  | zero => simp [hit]
  | succ n ih => rw [hit]; exact mul_nonneg (lit_nn _ _) (ih _ _)

def cons {α : Type} {n} (a : α) (x : Fin n → α) : Fin (n+1) → α :=
  Fin.cons (α := fun _ => α) a x

@[simp] lemma width_cons {n} (a : Option Bool) (t : Cube n) :
    width (cons a t) = width1 a + width t := by simp [width, cons]

@[simp] lemma hit_cons {n} (a : Option Bool) (t : Cube n) (z : Word (n+1)) :
    hit (cons a t) z = lit a (z 0) * hit t (Fin.tail z) := by simp [hit,cons]

/-- Sample the eight input pairs above the first output bit, then
leave the two suffixes as free arguments. -/
def head {n} (M : Side (n+1) → Side (n+1) → ℝ) (b : Bool) (x y : Side n) : ℝ :=
  (∑ i : Fin 4, ∑ e : Bool, M (cons (sample i b e) x) (cons i y)) / 8

def prof : ∀ {n}, (Side n → Side n → ℝ) → Word n → ℝ
  | 0, M, _ => M Fin.elim0 Fin.elim0
  | _+1, M, z => prof (head M (z 0)) (Fin.tail z)

theorem linear {n} {ι : Type} [Fintype ι] (w : ι → ℝ)
    (M : ι → Side n → Side n → ℝ) (z : Word n) :
    prof (fun x y => ∑ j, w j * M j x y) z = ∑ j, w j * prof (M j) z := by
  induction n with
  | zero => simp [prof]
  | succ n ih =>
    have h : head (fun x y => ∑ j, w j * M j x y) (z 0) =
        fun x y => ∑ j, w j * head (M j) (z 0) x y := by
      funext x y
      simp only [head, Fin.sum_univ_four, Fintype.sum_bool, ← sum_add_distrib,
        ← mul_div_assoc, Finset.sum_div, mul_add]
    simp only [prof, h]
    exact ih (fun j => head (M j) (z 0)) (Fin.tail z)

structure Expansion {n : ℕ} (f : Word n → ℝ) (γ C : ℝ) where
  I : Type
  fin : Fintype I
  cube : I → Cube n
  coeff : I → ℝ
  nn : ∀ j, 0 ≤ coeff j
  exact_sum : ∀ z, letI := fin; f z = ∑ j, coeff j * hit (cube j) z
  bound : ∀ z, letI := fin; ∑ j, γ ^ width (cube j) * (coeff j * hit (cube j) z) ≤ C

abbrev SideCost := ∀ n : ℕ, (Side n → ℝ) → ℝ

/-- A local factorization must hold on every pair of suffix inputs, before
their remaining outputs are known. Its cost is charged separately at each bit. -/
structure Split {n : ℕ} (γ : ℝ) (N : SideCost) (u v : Side (n+1) → ℝ) where
  I : Type
  fin : Fintype I
  a : I → Option Bool
  w : I → ℝ
  p : I → Side n → ℝ
  q : I → Side n → ℝ
  hw : ∀ j, 0 ≤ w j
  hp : ∀ j x, 0 ≤ p j x
  hq : ∀ j y, 0 ≤ q j y
  eq : ∀ b x y, letI := fin
        head (fun r t => u r * v t) b x y =
        ∑ j, (w j * lit (a j) b) * (p j x * q j y)
  cost : ∀ b, letI := fin
        ∑ j, (γ ^ width1 (a j) * (w j * lit (a j) b)) * (N n (p j) * N n (q j))
            ≤ N (n+1) u * N (n+1) v

def Step (γ : ℝ) (N : SideCost) : Prop :=
  ∀ n (u v : Side (n+1) → ℝ), (∀ x, 0 ≤ u x) → (∀ y, 0 ≤ v y) →
    Nonempty (Split γ N u v)

/-- Dimension-free tensorization of the local test on the literal 4×4 gadget. -/
theorem tensorize (γ : ℝ) (hg : 0 ≤ γ) (N : SideCost)
    (base : ∀ u, (∀ x, 0 ≤ u x) → N 0 u = u Fin.elim0) (step : Step γ N)
    (n : ℕ) (u v : Side n → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    Nonempty (Expansion (prof (fun x y => u x * v y)) γ (N n u * N n v)) := by
  induction n with
  | zero =>
    refine ⟨⟨Unit, inferInstance, fun _ => Fin.elim0, fun _ => u Fin.elim0 * v Fin.elim0,
       fun _ => mul_nonneg (hu _) (hv _), ?_, ?_⟩⟩
    · intro z; simp [prof,hit]
    · intro z; simp [width,hit,base _ hu,base _ hv]
  | succ n ih =>
    let S := Classical.choice (step n u v hu hv)
    let := S.fin
    let E := fun j => Classical.choice (ih (S.p j) (S.q j) (S.hp j) (S.hq j))
    let : ∀ j, Fintype (E j).I := fun j => (E j).fin
    refine ⟨⟨Σ j, (E j).I, inferInstance, fun jk => cons (S.a jk.1) ((E jk.1).cube jk.2),
        fun jk => S.w jk.1 * (E jk.1).coeff jk.2,
        fun jk => mul_nonneg (S.hw _) ((E _).nn _), ?_, ?_⟩⟩
    · intro z
      have hs := funext (fun x => funext (fun y => S.eq (z 0) x y))
      rw [prof, hs, linear (fun j => S.w j * lit (S.a j) (z 0))
        (fun j x y => S.p j x * S.q j y), Fintype.sum_sigma]
      apply sum_congr rfl
      intro j _
      rw [(E j).exact_sum, mul_sum]
      apply sum_congr rfl
      intro k _
      rw [hit_cons]
      ring
    · intro z
      refine le_trans ?_ (S.cost (z 0))
      rw [Fintype.sum_sigma]
      apply sum_le_sum
      intro j _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ((E j).bound (Fin.tail z))
        (mul_nonneg (pow_nonneg hg _) (mul_nonneg (S.hw _) (lit_nn _ _))))
      rw [mul_sum]
      apply le_of_eq
      apply sum_congr rfl
      intro k _
      rw [width_cons, hit_cons, pow_add]
      ring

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
