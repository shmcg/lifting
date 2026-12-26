module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
The four-bit masked two-address gadget and its reverse channel.

Alice's two signs are (++), (+-), (-+), (--). Bob's signed selectors
are +x₀, +x₁, -x₁, -x₀. The squared centered norm is at most 1/2.
The exact defect is half the squared coefficient on x₀x₁.
-/

@[expose] public section
namespace SOSLift.Gadget

open Finset

/-- The four columns are supported on 01, 02, 13 and 23 respectively. -/
def bit (x : Fin 4) (b : Fin 4) : Bool :=
  if x = 0 then decide (b = 0 ∨ b = 1)
  else if x = 1 then decide (b = 0 ∨ b = 2)
  else if x = 2 then decide (b = 1 ∨ b = 3)
  else decide (b = 2 ∨ b = 3)

def sign (x : Fin 4) (b : Fin 4) : ℝ := if bit x b then 1 else -1

def flip (b : Fin 4) : Fin 4 := ⟨3 - b.val, by omega⟩

theorem flip_involutive : Function.Involutive flip := by
  intro b
  fin_cases b <;> decide

theorem bit_flip (x : Fin 4) (b : Fin 4) : bit x (flip b) = !bit x b := by
  fin_cases x <;> fin_cases b <;> decide

theorem sign_flip (x : Fin 4) (b : Fin 4) : sign x (flip b) = -sign x b := by
  unfold sign
  rw [bit_flip]
  cases bit x b <;> simp

theorem row_balanced (x : Fin 4) : ∑ b, sign x b = 0 := by
  fin_cases x <;> simp +decide [Fin.sum_univ_four, sign, bit]

theorem column_balanced (b : Fin 4) : ∑ x, sign x b = 0 := by
  fin_cases b <;> simp +decide [Fin.sum_univ_four, sign, bit]

/-- Normalized sign transform. -/
noncomputable def transfer (u : Fin 4 → ℝ) (b : Fin 4) : ℝ := (∑ x, sign x b * u x) / 4

/-- The missing component is the product of Alice's two signs. -/
theorem variance_identity (u : Fin 4 → ℝ) :
    (∑ b, (transfer u b)^2) / 4 + ((u 0 - u 1 - u 2 + u 3) / 4)^2 / 2 =
      ((∑ x, (u x)^2) / 4 - ((∑ x, u x) / 4)^2) / 2 := by
  simp +decide [Fin.sum_univ_four, transfer, sign, bit]
  ring

theorem variance_bound (u : Fin 4 → ℝ) :
    (∑ b, (transfer u b)^2) / 4 ≤
      ((∑ x, (u x)^2) / 4 - ((∑ x, u x) / 4)^2) / 2 := by
  rw [← variance_identity]
  exact le_add_of_nonneg_right (by positivity)

theorem centered_bound (u : Fin 4 → ℝ) (h : ∑ x, u x = 0) :
    (∑ b, (transfer u b)^2) / 4 ≤ (1/2) * ((∑ x, (u x)^2) / 4) := by
  refine (variance_bound u).trans_eq ?_
  rw [h]
  ring

/-- Uniform conditional expectation of an address function on a fiber. -/
noncomputable def channel (u : Fin 4 → ℝ) (y : Fin 4 × Bool) : ℝ :=
  (∑ x, if bit x y.1 = y.2 then u x else 0) / 2

theorem channel_formula (u : Fin 4 → ℝ) (b : Fin 4) (s : Bool) :
    channel u (b,s) = (∑ x, u x) / 4 + (if s then transfer u b else -transfer u b) := by
  fin_cases b <;> cases s <;>
    simp +decide [Fin.sum_univ_four, channel, transfer, sign, bit] <;> ring

theorem channel_const (y : Fin 4 × Bool) :
    channel (fun _ => 1) y = 1 := by
  obtain ⟨b,s⟩ := y
  rw [channel_formula]
  simp [transfer, column_balanced]

theorem channel_centered_bound (u : Fin 4 → ℝ) (h : ∑ x, u x = 0) :
    (∑ y, (channel u y)^2) / 8 ≤ (1/2) * ((∑ x, (u x)^2) / 4) := by
  refine le_trans ?_ (centered_bound u h)
  apply le_of_eq
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, channel_formula, h]
  simp only [zero_div, zero_add, Bool.false_eq_true, ↓reduceIte, neg_sq, Finset.sum_add_distrib]
  ring

/-- The reverse-channel identity for arbitrary real tests of the joint law. -/
theorem channel_joint (u : Fin 4 → ℝ) (v : Fin 4 × Bool → ℝ) :
    (∑ b, ∑ x, u x * v (b, bit x b)) / 16 =
       (∑ y, channel u y * v y) / 8 := by
  rw [Fintype.sum_prod_type]
  have h (b : Fin 4) :
      (∑ x, u x * v (b, bit x b)) = 2 * ∑ s, channel u (b,s) * v (b,s) := by
    rw [Fintype.sum_bool]
    simp only [channel, div_eq_mul_inv, sum_mul]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    cases bit x b <;> simp <;> ring
  simp_rw [h]
  rw [← Finset.mul_sum]
  ring

/-- Sample the address in increasing order inside the two-element fiber. -/
def sample (b : Fin 4) (z e : Bool) : Fin 4 :=
  let c := if z then b else flip b
  if c = 0 then (if e then 1 else 0)
  else if c = 1 then (if e then 2 else 0)
  else if c = 2 then (if e then 3 else 1)
  else if e then 3 else 2

theorem bit_sample (b : Fin 4) (z e : Bool) : bit (sample b z e) b = z := by
  fin_cases b <;> cases z <;> cases e <;> decide

theorem sample_flip (b : Fin 4) (z e : Bool) :
    sample (flip b) (!z) e = sample b z e := by
  cases z <;> simp [sample, flip_involutive b]

theorem sample_injective (b : Fin 4) (z : Bool) : Function.Injective (sample b z) := by
  intro e e'
  fin_cases b <;> cases z <;> cases e <;> cases e' <;> decide


section Product
variable {ι : Type*}

def word (x : ι → Fin 4) (b : ι → Fin 4) (i : ι) := bit (x i) (b i)

def sampleWord (b : ι → Fin 4) (z e : ι → Bool) (i : ι) := sample (b i) (z i) (e i)

theorem word_sampleWord (b : ι → Fin 4) (z e : ι → Bool) :
    word (sampleWord b z e) b = z := by funext i; exact bit_sample _ _ _

def twist (w : ι → Bool) (b : ι → Fin 4) (i : ι) :=
  if w i then flip (b i) else b i

def shift (w z : ι → Bool) (i : ι) := (w i ^^ z i)

lemma sampleWord_twist (b : ι → Fin 4) (z w e : ι → Bool) :
    sampleWord (twist w b) (shift w z) e = sampleWord b z e := by
  funext i
  simp only [sampleWord, twist, shift]
  cases w i <;> simp [sample_flip]

lemma twist_twice (w : ι → Bool) (b : ι → Fin 4) :
    twist w (twist w b) = b := by
  funext i
  unfold twist
  cases w i <;> simp [flip_involutive (b i)]

lemma shift_twice (w z : ι → Bool) :
    shift (shift w z) z = w := by
  funext i
  unfold shift
  cases w i <;> cases z i <;> rfl

/-- For every fixed output z the paired-column randomization is exactly uniform. -/
def randomize (z : ι → Bool) : Equiv.Perm ((ι → Fin 4) × (ι → Bool)) where
  toFun p := (twist p.2 p.1, shift p.2 z)
  invFun p := (twist (shift p.2 z) p.1, shift p.2 z)
  left_inv := by intro p; simp only [shift_twice, twist_twice]
  right_inv := by intro p; simp only [shift_twice, twist_twice]

variable [Fintype ι] [DecidableEq ι]

theorem sampleWord_bijective (b : ι → Fin 4) :
    Function.Bijective (fun p : (ι → Bool) × (ι → Bool) => sampleWord b p.1 p.2) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · rintro ⟨z,e⟩ ⟨z',e'⟩ h
    change sampleWord b z e = sampleWord b z' e' at h
    have h' := congrArg (fun x => word x b) h
    simp only [word_sampleWord] at h'
    subst z'
    have he : e = e' := funext fun i => sample_injective (b i) (z i) (congrFun h i)
    subst e'
    rfl
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ← mul_pow]
    rfl

/-- The product sampler counts each address in the desired fiber exactly once.
This works for scalars and for matrices. -/
theorem sum_fiber {M : Type*} [AddCommMonoid M] (f : (ι → Fin 4) → M) (b : ι → Fin 4)
    (z : ι → Bool) :
    (∑ x, if word x b = z then f x else 0) = ∑ e, f (sampleWord b z e) := by
  let E := Equiv.ofBijective _ (sampleWord_bijective b)
  rw [← E.sum_comp (fun x => if word x b = z then f x else 0), Fintype.sum_prod_type]
  simp only [E, Equiv.ofBijective_apply, word_sampleWord]
  rw [Finset.sum_comm]
  simp

theorem fiber_size (b : ι → Fin 4) (z : ι → Bool) :
    (∑ x, if word x b = z then (1 : ℝ) else 0) = 2 ^ Fintype.card ι := by
  rw [sum_fiber (fun _ => (1 : ℝ))]
  simp

theorem sum_twist (z : ι → Bool) {M : Type*} [AddCommMonoid M]
    (f : (ι → Fin 4) → (ι → Bool) → M) :
    (∑ b, ∑ w, f (twist w b) (shift w z)) = ∑ b, ∑ t, f b t := by
  have h := Equiv.sum_comp (randomize z) (fun p => f p.1 p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h

end Product

end SOSLift.Gadget
