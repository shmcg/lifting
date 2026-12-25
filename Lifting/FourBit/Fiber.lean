module

public import Lifting.FourBit.Positive

/-!
# Uniform fibers of the four-bit gadget

For each choice of the columns, sampling the rows takes one independent
fair bit per coordinate. The resulting conditional average agrees with the
recursive profile used in the positive expansion.
-/

@[expose] public section
noncomputable section
namespace FourBit.Positive
open Finset
open scoped BigOperators
variable {n : ℕ}

def word (x y : Side n) : Word n := fun i => bit (x i) (y i)

def sampleWord (y : Side n) (z e : Word n) : Side n := fun i => sample (y i) (z i) (e i)

theorem word_sampleWord (y : Side n) (z e : Word n) : word (sampleWord y z e) y = z := by
  funext i
  exact bit_sample _ _ _

private theorem sample_injective (b : Fin 4) (z : Bool) : Function.Injective (sample b z) := by
  intro e e'
  fin_cases b <;> cases z <;> cases e <;> cases e' <;> decide

private theorem sampleWord_bijective (y : Side n) :
    Function.Bijective (fun p : Word n × Word n => sampleWord y p.1 p.2) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · rintro ⟨z,e⟩ ⟨z',e'⟩ h
    change sampleWord y z e = sampleWord y z' e' at h
    have h' := congrArg (fun x => word x y) h
    simp only [word_sampleWord] at h'
    subst z'
    have he : e = e' := funext fun i => sample_injective (y i) (z i) (congrFun h i)
    subst e'
    rfl
  · simp only [Word, Side, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, ← mul_pow]
    rfl

theorem sum_fiber (f : Side n → ℝ) (y : Side n) (z : Word n) :
    (∑ x, if word x y = z then f x else 0) = ∑ e, f (sampleWord y z e) := by
  let E := Equiv.ofBijective _ (sampleWord_bijective y)
  rw [← E.sum_comp (fun x => if word x y = z then f x else 0), Fintype.sum_prod_type]
  simp only [E, Equiv.ofBijective_apply, word_sampleWord]
  rw [Finset.sum_comm]
  simp

/-- Each output has exactly `8 ^ n` preimages. -/
theorem fiber_size (z : Word n) :
    (∑ y : Side n, ∑ x : Side n, if word x y = z then (1 : ℝ) else 0) = 8 ^ n := by
  simp_rw [sum_fiber (fun _ => (1 : ℝ))]
  simp [Word, Side, ← mul_pow]
  norm_num

private theorem average_cons {α : Type} [Fintype α] (f : (Fin (n+1) → α) → ℝ) :
    (𝔼 x, f x) = 𝔼 x : Fin n → α, 𝔼 a, f (cons a x) := by
  rw [expect_comm, ← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv fun _ => α) _ _ (fun _ => rfl)).symm

private theorem sample_cons (b : Fin 4) (y : Side n) (z : Word (n+1)) (a : Bool)
    (e : Word n) :
    sampleWord (cons b y) z (cons a e) =
      cons (sample b (z 0) a) (sampleWord y (Fin.tail z) e) := by
  funext i
  cases i using Fin.cases <;> simp [sampleWord,cons,Fin.tail]

private theorem mean_head (M : Side (n+1) → Side (n+1) → ℝ) (b : Bool) (x y : Side n) :
    head M b x y = 𝔼 i : Fin 4, 𝔼 a, M (cons (sample i b a) x) (cons i y) := by
  simp only [head,Fintype.expect_eq_sum_div_card,Fintype.card_bool,Fintype.card_fin, ← sum_div]
  norm_num
  ring

theorem prof_eq_sample (M : Side n → Side n → ℝ) (z : Word n) :
    prof M z = 𝔼 y, 𝔼 e, M (sampleWord y z e) y := by
  induction n with
  | zero =>
    have hy (y : Side 0) : y = Fin.elim0 := Subsingleton.elim _ _
    rw [prof]
    simp only [hy, Fintype.expect_const]
  | succ n ih =>
    rw [prof,ih]
    conv_rhs => rw [average_cons (n := n)]
    refine expect_congr rfl fun y _ => ?_
    simp_rw [average_cons (n := n) (α := Bool)]
    conv_rhs => rw [expect_comm]
    refine expect_congr rfl fun e _ => ?_
    simp only [mean_head,sample_cons]

/-- The profile is the ordinary uniform conditional mean on each output fiber. -/
theorem prof_eq_fiber (M : Side n → Side n → ℝ) (z : Word n) :
    prof M z = (∑ y, ∑ x, if word x y = z then M x y else 0) / 8 ^ n := by
  rw [prof_eq_sample]
  simp_rw [fun y => sum_fiber (fun x => M x y) y z]
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div, div_div,
    Word, Side, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  norm_num [← mul_pow]

theorem fiber_left_inverse (f : Word n → ℝ) (z : Word n) :
    prof (fun x y => f (word x y)) z = f z := by
  rw [prof_eq_sample]
  simp [word_sampleWord]

end FourBit.Positive
