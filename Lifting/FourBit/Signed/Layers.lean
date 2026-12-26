module

public import Lifting.FourBit.Signed.TwoTests
public import Lifting.FourBit.Signed.Distances
public import Lifting.FourBit.Signed.Difference
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Finite differences of layer averages

Counting edges in two consecutive Hamming layers identifies the difference
of averages with the average of coordinate derivatives. Iteration on a
character gives a falling-factorial bound, with no approximation.
-/

@[expose] public section
noncomputable section
namespace FourBit.Signed
open Finset
open scoped BigOperators
variable {n : ℕ}

def layerSum (P : Mask n → ℝ) (w : ℕ) : ℝ :=
  ∑ z, if weight z = w then P z else 0

def layer (P : Mask n → ℝ) (w : ℕ) : ℝ := layerSum P w / (n.choose w : ℝ)

lemma countLayer (n w : ℕ) :
    layerSum (fun _ : Mask n => 1) w = (n.choose w : ℝ) := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp [layerSum, weight, Nat.choose]
  | succ n ih =>
    unfold layerSum at *
    rw [← (Fin.consEquiv (n := n) (fun _ => Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    change (∑ z : Mask n, if weight (Fin.cons true z) = w then (1 : ℝ) else 0) +
      (∑ z : Mask n, if weight (Fin.cons false z) = w then (1 : ℝ) else 0) = _
    cases w <;> simp only [weight_cons_true, weight_cons_false, Nat.succ_ne_zero, ite_false,
      Nat.succ.injEq, sum_const_zero, zero_add, ih, Nat.choose_zero_right,
      Nat.choose_succ_succ, Nat.cast_add]

lemma meanLayer (P : Mask n → ℝ) : (𝔼 z : Mask n, layer P (weight z)) = 𝔼 z, P z := by
  have hs (F : Mask n → ℝ) :
      ∑ w ∈ range (n+1), layerSum F w = ∑ z, F z := by
    unfold layerSum
    rw [sum_comm]
    simp [mem_range, Nat.lt_succ_of_le (weight_le _)]
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ← hs, ← hs P]
  congr 1
  apply sum_congr rfl
  intro w hw
  have hp : (n.choose w : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hw))).ne'
  have he : layerSum (fun z : Mask n => layer P (weight z)) w =
      layer P w * layerSum (fun _ : Mask n => 1) w := by
    simp only [layerSum, mul_sum, mul_ite, mul_one, mul_zero]
    apply sum_congr rfl
    intro z _
    split <;> simp_all only
  rw [he, countLayer, layer, div_mul_cancel₀ _ hp]

private def putBit (i : Fin (n+1)) (b : Bool) (z : Mask n) : Mask (n+1) :=
  i.insertNth (α := fun _ => Bool) b z

private lemma weight_putBit (i : Fin (n+1)) (b : Bool) (z : Mask n) :
    weight (putBit i b z) = weight z + (if b then 1 else 0) := by
  rw [weight_eq_sum, Fin.sum_univ_succAbove _ i, weight_eq_sum]
  simp [putBit, add_comm]

private lemma countEdges (P : Mask (n+1) → ℝ) (w : ℕ) (b : Bool) :
    (∑ i, layerSum (fun z => P (putBit i b z)) w) =
      (if b then (w+1 : ℝ) else ((n+1-w : ℕ) : ℝ)) *
        layerSum P (w + if b then 1 else 0) := by
  let a := w + (if b then 1 else 0)
  have h (i : Fin (n+1)) : layerSum (fun z => P (putBit i b z)) w =
      ∑ x, if x i = b then (if weight x = a then P x else 0) else 0 := by
    rw [← (Fin.insertNthEquiv (fun _ => Bool) i).sum_comp, Fintype.sum_prod_type]
    change _ = ∑ c : Bool, ∑ z : Mask n, if putBit i c z i = b then
      (if weight (putBit i c z) = a then P (putBit i c z) else 0) else 0
    have hh (c : Bool) (z : Mask n) : putBit i c z i = c := Fin.insertNth_apply_same ..
    simp only [hh, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
    simp only [layerSum, weight_putBit, a, Nat.add_right_cancel_iff]
  simp_rw [h]
  rw [sum_comm]
  unfold layerSum
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : weight x = a
  · have h₀ : #{i | x i = false} = n + 1 - weight x := by
      have he := card_filter_add_card_filter_not (s := univ) (fun i => x i = true)
      simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at he
      unfold weight
      omega
    rw [ite_eq_left hx, ← sum_filter, sum_const, nsmul_eq_mul]
    cases b <;> simp [h₀, show #{i | x i = true} = weight x from rfl, hx, a]
  · unfold a at hx ⊢
    simp only [ite_eq_right hx, ite_self, sum_const_zero, mul_zero]

private def edge (P : Mask (n+1) → ℝ) (i : Fin (n+1)) (z : Mask n) : ℝ :=
  P (putBit i true z) - P (putBit i false z)

private lemma layer_step (P : Mask (n+1) → ℝ) {w : ℕ} (hw : w ≤ n) :
    (n + 1 : ℝ) * (layer P (w+1) - layer P w) = ∑ i, layer (edge P i) w := by
  have h₁ := Nat.choose_mul_succ_eq n w
  have h₂ := Nat.choose_succ_right_eq (n+1) w
  have ha : (n.choose w : ℝ) * (n+1) =
      ((n+1).choose w : ℝ) * ((n+1-w : ℕ) : ℝ) := by exact_mod_cast h₁
  have hb : (n.choose w : ℝ) * (n+1) =
      ((n+1).choose (w+1) : ℝ) * (w+1) := by
    exact_mod_cast h₁.trans h₂.symm
  have hc : (0:ℝ) < n.choose w := by exact_mod_cast Nat.choose_pos hw
  have hd : (0:ℝ) < (n+1).choose w := by exact_mod_cast Nat.choose_pos (by omega : w ≤ n+1)
  have he : (0:ℝ) < (n+1).choose (w+1) := by exact_mod_cast Nat.choose_pos (by omega : w+1 ≤ n+1)
  have h (i : Fin (n+1)) : layerSum (edge P i) w =
      layerSum (fun z => P (putBit i true z)) w -
      layerSum (fun z => P (putBit i false z)) w := by
    simp only [layerSum, edge, ← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    split <;> simp
  simp only [layer, h, div_eq_mul_inv, ← sum_mul, sum_sub_distrib, countEdges, ite_true,
    Bool.false_eq_true, ite_false, add_zero]
  rw [mul_sub, sub_mul]
  congr 1
  · field_simp
    nlinarith only [congrArg (fun t => t * layerSum P (w+1)) hb]
  · field_simp
    nlinarith only [congrArg (fun t => t * layerSum P w) ha]

lemma layer_scale (P : Mask n → ℝ) (c : ℝ) (w : ℕ) :
    layer (fun z => c * P z) w = c * layer P w := by
  simp only [layer, layerSum, ← mul_ite_zero, ← mul_sum, mul_div_assoc]

private def dropAt (s : Mask (n+1)) (i : Fin (n+1)) : Mask n := fun j => s (i.succAbove j)

private lemma drop_weight (s : Mask (n+1)) (i : Fin (n+1)) (hi : s i = true) :
    weight s = weight (dropAt s i) + 1 := by
  rw [weight_eq_sum, Fin.sum_univ_succAbove _ i, weight_eq_sum]
  simp only [hi, ite_true, dropAt, add_comm]
  rfl

private lemma char_put (s : Mask (n+1)) (i : Fin (n+1)) (b : Bool) (z : Mask n) :
    character s (putBit i b z) =
    (if s i then (if b then (1:ℝ) else -1) else 1) * character (dropAt s i) z := by
  unfold character
  rw [Fin.prod_univ_succAbove _ i]
  simp only [putBit, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, dropAt]
  rfl

private lemma diff_char (s : Mask (n+1)) {w : ℕ} (hw : w ≤ n) :
    (n+1:ℝ) * diff (layer (character s)) w =
      ∑ i ∈ univ.filter (fun i => s i), 2 * layer (character (dropAt s i)) w := by
  rw [diff, layer_step _ hw, sum_filter]
  apply sum_congr rfl
  intro i _
  have hh : edge (character s) i =
      fun z => (if s i then (2:ℝ) else 0) * character (dropAt s i) z := by
    funext z
    simp only [edge, char_put]
    cases s i <;> norm_num
    ring
  rw [hh, layer_scale]
  split <;> simp

private lemma iter_char (s : Mask (n+1)) (d w : ℕ) (hw : w+d ≤ n) :
    (n+1:ℝ) * (diff^[d+1]) (layer (character s)) w =
      ∑ i ∈ univ.filter (fun i => s i), 2 * (diff^[d]) (layer (character (dropAt s i))) w := by
  induction d generalizing w with
  | zero => simpa using diff_char s hw
  | succ d ih =>
    rw [Function.iterate_succ_apply' diff (d+1), diff, mul_sub,
      ih _ (by omega), ih _ (by omega), ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [Function.iterate_succ_apply' diff d, diff, mul_sub]

/-- The d-th difference of a layer character average has a falling-factorial
bound. The dimensions that do not occur in the character contribute zero. -/
theorem layer_difference (s : Mask n) (d w : ℕ) (hw : w+d ≤ n) :
    |(diff^[d]) (layer (character s)) w| * n.descFactorial d ≤
      2^d * ((weight s).descFactorial d : ℝ) := by
  induction d generalizing n w with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.descFactorial_zero, Nat.cast_one, mul_one,
      pow_zero]
    have hp : (0:ℝ) < n.choose w := by exact_mod_cast Nat.choose_pos hw
    rw [layer, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul, ← countLayer]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro z _
    rcases character_sign s z with h|h <;> simp [h, apply_ite abs]
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc,
        mul_comm _ (n+1:ℝ), ← abs_of_pos (show (0:ℝ)<n+1 by positivity), ← abs_mul]
      rw [iter_char s d w (by omega)]
      refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      rw [sum_mul]
      calc
        _ ≤ ∑ _i ∈ univ.filter (fun i => s i),
            2 * (2^d * (((weight s - 1).descFactorial d) : ℝ)) := by
          apply sum_le_sum
          intro i hi
          have e := drop_weight s i (mem_filter.mp hi).2
          rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_assoc, e, Nat.add_sub_cancel]
          exact mul_le_mul_of_nonneg_left (ih _ _ (by omega)) (by norm_num)
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, show #{i | s i = true} = weight s from rfl]
          cases weight s with
          | zero => simp [Nat.descFactorial_succ]
          | succ j => rw [Nat.succ_descFactorial_succ, Nat.succ_sub_one, Nat.cast_mul, pow_succ]; ring

end FourBit.Signed
