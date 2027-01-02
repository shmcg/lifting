import Lifting.Analytic.InfoBlock
import Lifting.Analytic.InfoCost

/-! Joint and marginal formulas for the internal information functional. -/
noncomputable section
namespace Pointwise
open Balanced (Word)
open Balanced.Positive Arbitrary Real Finset
open scoped Classical BigOperators
variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ}

variable (G : Gadget X Y) (z : Word n) (M : (Fin n → X) → (Fin n → Y) → ℝ)

lemma profile_nn (hm : ∀ x y, 0 ≤ M x y) : 0 ≤ profile G M z :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    mul_nonneg (hm _ _) (prod_nonneg fun _ _ => G.dens_nonneg _ _ _)

lemma profile_mono {A B : (Fin n → X) → (Fin n → Y) → ℝ}
    (h : ∀ x y, A x y ≤ B x y) : profile G A z ≤ profile G B z :=
  expect_le_expect fun _ _ => expect_le_expect fun _ _ =>
    mul_le_mul_of_nonneg_right (h _ _) (prod_nonneg fun _ _ => G.dens_nonneg _ _ _)

lemma rows (a : (Fin n → X) → ℝ) :
    profile G (fun x y => M x y * a x) z = 𝔼 x, rowMass G z M x * a x := by
  unfold profile rowMass
  simp_rw [expect_mul]
  exact expect_congr rfl fun x _ => expect_congr rfl fun y _ => by ring

lemma cols (b : (Fin n → Y) → ℝ) :
    profile G (fun x y => M x y * b y) z = 𝔼 y, colMass G z M y * b y := by
  unfold profile colMass
  simp_rw [expect_mul]
  rw [expect_comm]
  exact expect_congr rfl fun x _ => expect_congr rfl fun y _ => by ring

lemma row_sum : (𝔼 x, rowMass G z M x) = profile G M z := rfl
lemma col_sum : (𝔼 y, colMass G z M y) = profile G M z := expect_comm _ _ _

lemma internal_eq :
    internal G z M =
      profile G (fun x y => M x y * incline (M x y) (rowMass G z M x) (colMass G z M y)) z := by
  rw [internal, ← rows G z M (fun x => log (rowMass G z M x)),
    ← cols G z M (fun y => log (colMass G z M y))]
  simp only [profile, mul_expect, ← expect_sub_distrib]
  exact expect_congr rfl fun x _ => expect_congr rfl fun y _ => by unfold incline; ring

lemma internal_factor (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ)
    (h : ∀ x y, M x y = u x * v y) :
    internal G z M =
      2 * ((𝔼 x, rowMass G z M x * log (u x)) + (𝔼 y, colMass G z M y * log (v y))) -
        (𝔼 x, rowMass G z M x * log (rowMass G z M x)) -
        (𝔼 y, colMass G z M y * log (colMass G z M y)) := by
  rw [internal, ← rows G z M (fun x => log (u x)), ← cols G z M (fun y => log (v y))]
  congr 3
  simp only [profile, ← expect_add_distrib]
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
  rw [h]
  by_cases hu : u x = 0
  · simp [hu]
  by_cases hv : v y = 0
  · simp [hv]
  rw [log_mul hu hv]
  ring

lemma rowPower (k : ℕ) (x : Fin (k*n) → X) :
    rowMass G (repeatWord k z) (fun a b => ∏ i : Fin k, M (blocks k n X a i) (blocks k n Y b i)) x =
      copies k (rowMass G z M) x := by
  let F := fun (i : Fin k) y => M (blocks k n X x i) y * density G z (blocks k n X x i) y
  change (𝔼 y, (∏ i, M (blocks k n X x i) (blocks k n Y y i)) * density G (repeatWord k z) x y) =
    ∏ i, 𝔼 y, F i y
  rw [← Balanced.Signed.tensorMean F]
  refine Fintype.expect_equiv (blocks k n Y) _ _ fun y => ?_
  rw [block_density]
  simp only [repeatWord, Equiv.apply_symm_apply,F,prod_mul_distrib]

lemma colPower (k : ℕ) (y : Fin (k*n) → Y) :
    colMass G (repeatWord k z) (fun a b => ∏ i : Fin k, M (blocks k n X a i) (blocks k n Y b i)) y =
      copies k (colMass G z M) y := by
  let F := fun (i : Fin k) x => M x (blocks k n Y y i) * density G z x (blocks k n Y y i)
  change (𝔼 x, (∏ i, M (blocks k n X x i) (blocks k n Y y i)) * density G (repeatWord k z) x y) =
    ∏ i, 𝔼 x, F i x
  rw [← Balanced.Signed.tensorMean F]
  refine Fintype.expect_equiv (blocks k n X) _ _ fun x => ?_
  rw [block_density]
  simp only [repeatWord, Equiv.apply_symm_apply,F,prod_mul_distrib]

end Pointwise
