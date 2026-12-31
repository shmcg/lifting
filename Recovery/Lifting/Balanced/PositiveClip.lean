import Lifting.Balanced.PositiveCut

noncomputable section
namespace Balanced.Positive
open Finset
open scoped BigOperators
variable {n : ℕ}

lemma sum_masks (f : Mask (n+1) → ℝ) :
    ∑ t, f t = (∑ s : Mask n, f (insert 0 (next s))) + ∑ s : Mask n, f (next s) := by
  rw [← (splitMasks n).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

lemma cut_cons (a : Option Bool) (f : Word n → ℝ) (d : ℕ) (b : Bool) (w : Word n) :
    cutFourier (d+1) (pre a f) (Fin.cons b w) =
      lit a b * cutFourier (d+1-width1 a) f w +
        (if a = none then 0 else 1/2) * level (d+1) f w := by
  have h (s : Mask n) : chi (insert 0 (next s)) (Fin.cons b w) = sgn b * chi s w := by
    rw [← shift_chi s b w]
    unfold chi
    rw [prod_insert (not_mem_next _), Fin.cons_zero]
  rw [cutFourier, sum_masks, ← sum_add_distrib, cutFourier, level,
    mul_sum,mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rw [card_insert_of_notMem (not_mem_next _), show (next s).card = s.card from card_map _,
    shift_fourier, shift_fourier', shift_chi, h]
  have e : s.card + 1 ≤ d+1 ↔ s.card ≤ d := by omega
  simp only [e]
  cases a with
  | none => simp [width1,lit]
  | some c =>
    have hx : lit (some c) false + lit (some c) true = 1 := by cases c <;> simp [lit]
    have hy : (lit (some c) false - lit (some c) true) * sgn b = 2*lit (some c) b - 1 := by
      cases c <;> cases b <;> norm_num [lit,sgn]
    simp only [width1, show some c ≠ (none : Option Bool) by simp, ↓reduceIte, Nat.add_sub_cancel, hx]
    by_cases hs : s.card ≤ d
    · simp only [hs, show s.card ≤ d+1 by omega, show s.card ≠ d+1 by omega, ↓reduceIte]
      linarith only [congrArg (· * (fourier f s * chi s w)) hy]
    by_cases hs' : s.card = d+1
    · simp only [hs', show ¬d+1 ≤ d by omega, ↓reduceIte, le_refl]
      ring
    · simp only [hs, hs', show ¬ s.card ≤ d+1 by omega, ↓reduceIte]
      ring

lemma cut_pre (a : Option Bool) (f : Word n → ℝ) (d : ℕ) (z : Word (n+1)) :
    cutFourier (d+1) (pre a f) z =
      pre a (cutFourier (d+1-width1 a) f) z +
        (if a = none then 0 else 1/2) * level (d+1) f (Fin.tail z) := by
  obtain ⟨⟨b,w⟩,rfl⟩ := (Fin.consEquiv fun _ : Fin (n+1) => Bool).surjective z
  exact cut_cons a f d b w

lemma cut_sum {I : Type} [Fintype I] (w : I → ℝ) (f : I → Word n → ℝ) (d : ℕ) (z : Word n) :
    cutFourier d (fun x => ∑ i, w i * f i x) z = ∑ i, w i * cutFourier d (f i) z := by
  simp only [cutFourier, fourier, sum_mul, expect_sum_comm, mul_sum, mul_assoc, ← mul_expect]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  split <;> simp [*]

variable {r γ l : ℝ}

/-- The shift needed at cutoff d. -/
def eta (γ r : ℝ) (d : ℕ) := 1 / (γ-r) / r^d

lemma eta_nn (hr : 1 < r) (hγ : r < γ) (d : ℕ) : 0 ≤ eta γ r d := by
  have := sub_pos.mpr hγ
  have : 0 < r := by linarith
  unfold eta
  positivity

def tip (a : Option Bool) := if a = none then (0:ℝ) else 1/2
def bill (γ r : ℝ) (d : ℕ) (a : Option Bool) (C : ℝ) (b : Bool) :=
  lit a b * (eta γ r (d+1-width1 a) * C) + tip a * (C / r^(d+1))

lemma paid {f : Word n → ℝ} (d : ℕ) {C : ℝ} (hr : 1 < r) (hl : r ≤ l)
    (h : weightedMass l f ≤ C) :
    Conical (d+1) (fun w => level (d+1) f w + (C / r^(d+1))) := by
  have hpos : 0 < r := by linarith
  have he : mass (d+1) f ≤ C/r^(d+1) := by
    rw [le_div_iff₀ (by positivity : 0 < r^(d+1)),mul_comm]
    have hnn : 0 ≤ mass (d+1) f := sum_nonneg fun _ _ => by split <;> simp
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le hl _) hnn).trans
      ((mass_bound (hr.le.trans hl) _ _).trans h)
  simpa only [add_assoc, add_sub_cancel] using Conical.add (Conical.paidLevel f (d+1))
    (Conical.const (sub_nonneg.mpr he))

lemma branch {f : Word n → ℝ} (d : ℕ) (a : Option Bool) {C : ℝ} (hr : 1 < r) (hl : r ≤ l)
    (h : weightedMass l f ≤ C)
    (hrec : Conical (d+1-width1 a) (fun w => cutFourier (d+1-width1 a) f w +
        eta γ r (d+1-width1 a) * C)) :
    Conical (d+1) (fun z => cutFourier (d+1) (pre a f) z + bill γ r d a C (z 0)) := by
  have hA := Conical.prefixBit (d := d+1) a hrec
    (by unfold width1; split <;> omega)
  have hB := Conical.scale (show 0 ≤ tip a by unfold tip; split <;> norm_num)
    (Conical.prefixBit (d := d+1) none (paid d hr hl h) (by simp [width1]))
  convert Conical.add hA hB using 1
  funext z
  rw [cut_pre]
  simp only [pre, bill, tip, show ∀ b, lit none b = 1 from fun b => by simp [lit]]
  ring

lemma bill_eq (hr : 1 < r) (hγ : r < γ) (d : ℕ) (a : Option Bool) (C : ℝ) (b : Bool) :
    bill γ r d a C b = eta γ r (d+1) * (γ ^ width1 a *
      ((r/γ) * lit a b + (1-r/γ) * (lit a false + lit a true) / 2) * C) := by
  have h1 : 0 < r := by linarith
  have h2 : 0 < γ := by linarith
  have h3 : 0 < γ-r := by linarith
  cases a with
  | none => simp only [bill, width1, tip, ↓reduceIte, show ∀ b, lit none b = 1 from fun b => by simp [lit], pow_zero, Nat.sub_zero]; ring
  | some c =>
    have hsum : lit (some c) false + lit (some c) true = 1 := by cases c <;> simp [lit]
    simp only [bill, eta, width1, tip, hsum, show some c ≠ none by simp,
      ↓reduceIte, Nat.add_sub_cancel, pow_succ]
    field_simp

end Balanced.Positive
