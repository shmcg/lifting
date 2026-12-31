import Lifting.Arbitrary.Low
import Lifting.Arbitrary.Expansion
import Lifting.Balanced.PositiveApprox

/-! Exponential width tails or exponentially good conical approximation both
give an absolute, dimension-free degree bound on every Boolean rectangle. -/
noncomputable section
namespace Arbitrary
open Finset Balanced.Positive
open Balanced (Word)
variable {n : ℕ} {p r C B : ℝ}

lemma conical_cube {s : Pattern n} {d : ℕ} (hs : width s ≤ d) :
    Conical d (cube s) := by
  let a := univ.filter fun i => s i ≠ none
  have ha : a.card = width s := by
    unfold a
    rw [Finset.card_eq_sum_ones, sum_filter]
    simp [width, width1, ite_not]
  refine .localTerm a (ha.trans_le hs) _ (cube_nn _) ?_
  intro x y h
  refine prod_congr rfl (fun i _ => ?_)
  by_cases hi : s i = none
  · simp [lit, hi]
  · rw [h i (by simp [a, hi])]

/-- Discard the subcubes of width greater than d. The error bound holds
pointwise, with the same truncation for all words. -/
lemma truncate_expansion {f : Word n → ℝ} (E : Expansion r C f) (hr : 1 < r) (d : ℕ) :
    ∃ q, Conical d q ∧ ∀ z, |f z - q z| ≤ C/r^(d+1) := by
  let := E.fin
  let g (i : E.I) (z : Word n) :=
    if width (E.s i) ≤ d then E.c i * cube (E.s i) z else 0
  have hg (i : E.I) : Conical d (g i) := by
    by_cases h : width (E.s i) ≤ d
    · simpa only [g, ite_eq_left h] using Conical.scale (E.nn i) (conical_cube h)
    · simpa only [g, ite_eq_right h] using
        Conical.const (n := n) (d := d) (le_refl (0 : ℝ))
  refine ⟨fun z => ∑ i, g i z, Conical.sum _ _ hg, ?_⟩
  have hr' : 0 < r := by linarith
  intro z
  rw [E.eq, ← sum_sub_distrib, le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)) ?_
  rw [mul_sum]
  refine le_trans (sum_le_sum (fun i _ => ?_)) (E.price z)
  have hnn := mul_nonneg (E.nn i) (cube_nn (E.s i) z)
  unfold g
  split
  · rw [sub_self, abs_zero, mul_zero]
    exact mul_nonneg (by positivity) hnn
  · next h =>
    rw [sub_zero, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr.le (Nat.lt_of_not_ge h)) hnn

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {G : Gadget X Y}

theorem low_of_positive (hp : 1 < p) (hr : 1 < r) (H : PositiveRecovery G r p) :
    Low G := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt 64 hr
  refine ⟨d+1, ?_⟩
  intro n u v hu hv
  obtain ⟨E⟩ := H n (fun x y => u x * v y) (fun _ : Unit => u) (fun _ => v)
    (fun _ x => by rcases hu x with h|h <;> simp [h])
    (fun _ y => by rcases hv y with h|h <;> simp [h]) (by simp)
  obtain ⟨q,hq,ha⟩ := truncate_expansion E hr d
  refine ⟨q,hq.degree,fun z => (ha z).trans ?_⟩
  simp only [Fintype.sum_unique]
  have hb : normp p u * normp p v ≤ 1 :=
    (mul_le_of_le_one_left (np_nn _ _) (boolean_norm u hu hp)).trans (boolean_norm v hv hp)
  have ht : 64 ≤ r^(d+1) := hd.le.trans (pow_le_pow_right₀ hr.le (Nat.le_succ _))
  exact div_le_div₀ (by norm_num) hb (by norm_num) ht

theorem low_of_conical (hp : 1 < p) (hr : 1 < r) (hB : 0 < B)
    (H : ConicalRecovery G r p B) : Low G := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (64 * B) hr
  refine ⟨d+1, ?_⟩
  intro n u v hu hv
  obtain ⟨q,hq,ha⟩ := H n d (fun x y => u x * v y) (fun _ : Unit => u) (fun _ => v)
    (fun _ x => by rcases hu x with h|h <;> simp [h])
    (fun _ y => by rcases hv y with h|h <;> simp [h]) (by simp)
  refine ⟨q,hq.degree,fun z => (abs_le_fourier _ z).trans (ha.trans ?_)⟩
  simp only [Fintype.sum_unique]
  have hb : normp p u * normp p v ≤ 1 :=
    (mul_le_of_le_one_left (np_nn _ _) (boolean_norm u hu hp)).trans (boolean_norm v hv hp)
  have hr' : 0 < r := by linarith
  refine (mul_le_of_le_one_right (by positivity) hb).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith

end Arbitrary
