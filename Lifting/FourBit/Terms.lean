module

public import Lifting.FourBit.Factors
public import Lifting.FourBit.Norm
public import Lifting.FourBit.Scale

/-!
# The split at one scale

The tag is free or one of the two literal values. The second index picks
one of two rank-one terms. At a given output only four of the six terms
contribute, and both sides are charged the same weights.
-/

@[expose] public section
noncomputable section
namespace FourBit.Positive
open Finset

abbrev Term := Option Bool × Bool

def signVal (b : Bool) : ℝ := if b then 1 else -1

def weight (l : ℝ) (i : Term) : ℝ :=
  match i.1 with
  | none => (if i.2 then 1 else slope l ^ 2) / ((1 + slope l ^ 2) * (1 - l ^ 2))
  | some _ => 1/2

def factor (bob : Bool) (l : ℝ) (i : Term) (v : ℝ) : ℝ :=
  let H := max l |v|
  match i.1 with
  | none =>
    let w := if i.2 then -slope l else (slope l)⁻¹
    if bob then freeB l H w else freeA l H w
  | some b =>
    let t := if bob then signVal b * v else v
    if i.2 then H + t else H - t

theorem weight_nn {l : ℝ} (hl : 0 ≤ l) (hc : l ≤ 4/5) (i : Term) :
    0 ≤ weight l i := by
  have h : 0 < 1 - l ^ 2 := by nlinarith
  rcases i with ⟨_|b,e⟩ <;> cases e <;> simp only [weight, ↓reduceIte, Bool.false_eq_true] <;>
    positivity

theorem factor_nn {l : ℝ} (hl : 0 ≤ l) (hc : l ≤ 4/5) (bob : Bool)
    (i : Term) {v : ℝ} (hv : |v| ≤ if bob then (10:ℝ)/11 else 11/10) :
    0 ≤ factor bob l i v := by
  have h := abs_le.mp (le_max_right l |v|)
  rcases i with ⟨_|b,e⟩
  · cases bob
    · have ha := free_nonneg hl hc (le_max_left l |v|) (max_le (by linarith) hv)
        (le_refl l) (by linarith)
      cases e
      · exact ha.2.2.1
      · exact ha.1
    · have hb := free_nonneg hl hc (le_refl l) (by linarith)
        (le_max_left l |v|) (max_le (by linarith) hv)
      cases e
      · exact hb.2.2.2
      · exact hb.2.1
  · cases bob <;> cases b <;> cases e <;> simp only [factor, signVal, ↓reduceIte, Bool.false_eq_true] <;> linarith

theorem terms_eq {l : ℝ} (hl : 0 ≤ l) (hc : l ≤ 4/5) (b : Bool) (f g : ℝ) :
    (∑ i : Term, (weight l i * lit i.1 b) *
      (factor false l i f * factor true l i g)) = 1 + signVal b * f * g := by
  have ha := free_identity hl hc (slope_pos hc) (max l |f|) (max l |g|)
  have hb := literal_identity (max l |f|) (max l |g|) f g (signVal b)
  cases b <;> simp [Fintype.sum_prod_type, Fintype.sum_option,
    factor, weight, lit, signVal] at hb ⊢ <;>
    simp only [div_eq_mul_inv, mul_inv_rev] at ha ⊢ <;> linear_combination ha + hb

variable {α : Type} [Fintype α] {μ : α → ℝ}

private theorem free_bound (hμ : Law μ) (H : α → ℝ) {l : ℝ}
    (hl : 0 ≤ l) (hc : l ≤ 4/5) (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ∀ v, (F l v (-slope l)^2 + slope l ^ 2 * F l v (slope l)⁻¹ ^ 2) /
      (1 + slope l ^ 2) = (1-l*v)^2 + (v-l)^2) :
    weight l (none,true) * lp μ (fun x => F l (H x) (-slope l)) ^ 2 +
    weight l (none,false) * lp μ (fun x => F l (H x) (slope l)⁻¹) ^ 2 ≤
      (en μ (fun x => 1-l*H x) + en μ (fun x => H x-l))/(1-l^2) := by
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (lp_sq_le hμ _) (weight_nn hl hc _))
    (mul_le_mul_of_nonneg_left (lp_sq_le hμ _) (weight_nn hl hc _))).trans_eq ?_
  unfold en avg
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro x _
  simp only [weight, ↓reduceIte, Bool.false_eq_true]
  rw [← mul_add, ← hF]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

def charge (l : ℝ) (b : Bool) (i : Term) : ℝ :=
  gain ^ width1 i.1 * (weight l i * lit i.1 b)

theorem terms_bound (hμ : Law μ) (f : α → ℝ) {l : ℝ} (hl : 0 ≤ l) (hc : l ≤ 4/5)
    (bob b : Bool) :
    (∑ i : Term, charge l b i * lp μ (fun x => factor bob l i (f x)) ^ 2) ≤
      sideEnergy μ f l := by
  let H := fun x => max l |f x|
  have ha := free_bound hμ H hl hc freeA (fun v => (free_energy (slope_pos hc) l v).1)
  have hb := free_bound hμ H hl hc freeB (fun v => (free_energy (slope_pos hc) l v).2)
  unfold H at ha hb
  cases bob <;> cases b <;> simp [Fintype.sum_prod_type, Fintype.sum_option,
    ← sub_eq_add_neg, factor, charge, lit, width1, sideEnergy, signVal, weight] at ha hb ⊢ <;>
    first | linarith only [ha] | linarith only [hb]

end FourBit.Positive
