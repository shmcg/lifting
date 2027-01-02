import Lifting.Sampling.Law
import Lifting.Arbitrary.Fiber

/-!
# Lifting and pushing laws

The output of a uniform input pair has law `base G`, including for
unbalanced gadgets. Conditioning on the output defines a right inverse
to pushing forward. It preserves total variation, even for sublaws.
-/
noncomputable section
namespace Arbitrary.Sampling
open Finset
open Balanced (Word)
open Balanced.Signed (tensorMean)
open Gadget (unif unif_mean)
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

lemma unif_pos (U : Type) [Fintype U] [Nonempty U] : 0 < unif U := by
  unfold unif
  positivity

lemma unif_sum (U : Type) [Fintype U] [Nonempty U] : (∑ _ : U, unif U) = 1 := by
  simpa only [mul_one, Fintype.expect_const] using unif_mean (fun _ : U => (1 : ℝ))

variable (G : Gadget X Y)

theorem sum_push (P : (Fin n → X) → (Fin n → Y) → ℝ) :
    (∑ z, push G P z) = ∑ x, ∑ y, P x y := by
  unfold push
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp

theorem push_law {P : (Fin n → X) → (Fin n → Y) → ℝ} (hP : Law₂ P) :
    Law (push G P) := by
  refine ⟨fun z => sum_nonneg fun x _ => sum_nonneg fun y _ => ?_, (sum_push G P).trans hP.2⟩
  exact ite_nonneg (hP.1 x y) le_rfl

lemma push_tv (P Q : (Fin n → X) → (Fin n → Y) → ℝ) :
    tv (push G P) (push G Q) ≤ tv₂ P Q := by
  apply sub_le_sub_left
  rw [← sum_push G (fun x y => min (P x y) (Q x y))]
  refine sum_le_sum fun z _ => le_min ?_ ?_
  · refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    split <;> simp
  · refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    split <;> simp

lemma base_pos (z : Word n) : 0 < base G z :=
  prod_pos fun _ _ => G.freq_pos _

private lemma prod_dens (z : Word n) (x : Fin n → X) (y : Fin n → Y) :
    (∏ i, G.dens (z i) (x i) (y i)) =
      if (fun i => G.g (x i) (y i)) = z then (base G z)⁻¹ else 0 := by
  split
  · subst z
    simp [base, Gadget.dens, Gadget.edge]
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by simp [Gadget.dens, Gadget.edge, hi])

/-- Convert a lifted matrix density to an output sublaw. -/
theorem push_profile (M : (Fin n → X) → (Fin n → Y) → ℝ) :
    push G (fun x y => unif (Fin n → X) * unif (Fin n → Y) * M x y) =
      fun z => base G z * profile G M z := by
  funext z
  simp only [push, profile, ← unif_mean, mul_sum, prod_dens]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split
  · have h := (base_pos G z).ne'
    field_simp
  · simp

theorem lift_base_mul (h : Word n → ℝ) (x : Fin n → X) (y : Fin n → Y) :
    lift G (fun z => base G z * h z) x y =
      unif (Fin n → X) * unif (Fin n → Y) * h (fun i => G.g (x i) (y i)) := by
  unfold lift
  rw [mul_div_cancel_left₀ _ (base_pos G _).ne']

theorem push_lift (p : Word n → ℝ) : push G (lift G p) = p := by
  unfold lift
  rw [push_profile]
  funext z
  rw [profile_eq_fiber]
  have he (a) (ha : a ∈ fiber G z) :
      (fun i => G.g (a.1 i) (a.2 i)) = z := funext (mem_filter.mp ha).2
  refine Eq.trans (congrArg (base G z * ·) (expect_congr (g := fun _ => p z / base G z) rfl (fun a ha => ?_))) ?_
  · exact congrArg (fun u => p u / base G u) (he a ha)
  · rw [expect_const (fiber_nonempty G z), mul_div_cancel₀ _ (base_pos G z).ne']

theorem sum_lift (p : Word n → ℝ) : (∑ x, ∑ y, lift G p x y) = ∑ z, p z := by
  rw [← sum_push G (lift G p), push_lift]

theorem lift_law {p : Word n → ℝ} (hp : Law p) : Law₂ (lift G p) := by
  refine ⟨fun x y => mul_nonneg ?_ (div_nonneg (hp.1 _) (base_pos G _).le),
    (sum_lift G p).trans hp.2⟩
  unfold unif
  positivity

theorem base_law : Law (base G (n := n)) := by
  obtain ⟨x, y, _⟩ := G.onto true
  let _ : Nonempty X := ⟨x⟩
  let _ : Nonempty Y := ⟨y⟩
  refine ⟨fun z => (base_pos G z).le, ?_⟩
  rw [← sum_lift G]
  have e (x : Fin n → X) (y : Fin n → Y) :
      lift G (base G) x y = unif (Fin n → X) * unif (Fin n → Y) := by
    unfold lift
    rw [div_self (base_pos G _).ne', mul_one]
  simp only [e, ← mul_sum, unif_sum, mul_one]

theorem tv₂_lift (p q : Word n → ℝ) : tv₂ (lift G p) (lift G q) = tv p q := by
  unfold tv₂ tv
  rw [← sum_lift G (fun z => min (p z) (q z))]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have hn : 0 ≤ unif (Fin n → X) * unif (Fin n → Y) := by unfold unif; positivity
  simp only [lift, div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.mpr (base_pos G _).le),
    mul_min_of_nonneg _ _ hn]

private lemma lift_sum (p : Word n → ℝ) (x : Fin n → X) (y : Fin n → Y) :
    lift G p x y = ∑ z, unif (Fin n → X) * unif (Fin n → Y) *
      (p z * ∏ i, G.dens (z i) (x i) (y i)) := by
  simp [prod_dens, lift, div_eq_mul_inv]

theorem lift_uniform [Regular G] {p : Word n → ℝ} (hp : Law p) :
    UniformMarginals (lift G p) := by
  constructor
  · intro x
    simp_rw [lift_sum G p x]
    rw [sum_comm]
    have e (z : Word n) :
        (∑ y : Fin n → Y, unif (Fin n → Y) * ∏ i, G.dens (z i) (x i) (y i)) = 1 := by
      rw [unif_mean, tensorMean (fun i y => G.dens (z i) (x i) y)]
      simp only [G.row, prod_const_one]
    calc
      _ = ∑ z, unif (Fin n → X) * p z * 1 := by
        refine sum_congr rfl fun z _ => ?_
        rw [← e z, mul_sum]
        exact sum_congr rfl fun y _ => by ring
      _ = _ := by simp only [mul_one, ← mul_sum, hp.2]
  · intro y
    simp_rw [fun x => lift_sum G p x y]
    rw [sum_comm]
    have e (z : Word n) :
        (∑ x : Fin n → X, unif (Fin n → X) * ∏ i, G.dens (z i) (x i) (y i)) = 1 := by
      rw [unif_mean, tensorMean (fun i x => G.dens (z i) x (y i))]
      simp only [G.col, prod_const_one]
    calc
      _ = ∑ z, unif (Fin n → Y) * p z * 1 := by
        refine sum_congr rfl fun z _ => ?_
        rw [← e z, mul_sum]
        exact sum_congr rfl fun x _ => by ring
      _ = _ := by simp only [mul_one, ← mul_sum, hp.2]

end Arbitrary.Sampling
