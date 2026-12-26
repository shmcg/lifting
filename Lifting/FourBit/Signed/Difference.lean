module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# Divided differences on integer knots

Deleting either endpoint produces the recurrence for divided differences.
Inserting a missing knot and applying that recurrence twice bounds the
functional by its values on two shorter intervals. Only consecutive knots
remain, where the functional is the normalized forward difference.
-/

@[expose] public section
noncomputable section
namespace FourBit.Signed
open Finset

/-- Divided difference of a function on an unordered set of distinct knots. -/
def dd (T : Finset ℕ) (P : ℕ → ℝ) : ℝ :=
  ∑ t ∈ T, P t / ∏ u ∈ T.erase t, ((t : ℝ) - (u : ℝ))

/-- Forward difference at one integer position. -/
def diff (P : ℕ → ℝ) (w : ℕ) : ℝ := P (w + 1) - P w

theorem dd_erase {T : Finset ℕ} {a : ℕ} (ha : a ∈ T) (P : ℕ → ℝ) :
    dd (T.erase a) P = dd T (fun t => (t - (a : ℝ)) * P t) := by
  unfold dd
  rw [← sum_erase_add _ _ ha]
  simp only [sub_self, zero_mul, zero_div, add_zero]
  apply sum_congr rfl
  intro t ht
  obtain ⟨hne,ht'⟩ := mem_erase.mp ht
  have hat := mem_erase.mpr ⟨hne.symm, ha⟩
  rw [erase_right_comm, ← mul_prod_erase _ (fun u : ℕ => (t : ℝ) - u) hat]
  exact (mul_div_mul_left _ _ (sub_ne_zero.mpr (by exact_mod_cast hne))).symm

theorem dd_recurrence {T : Finset ℕ} {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T)
    (P : ℕ → ℝ) :
    dd (T.erase a) P - dd (T.erase b) P = ((b : ℝ) - a) * dd T P := by
  rw [dd_erase ha, dd_erase hb]
  unfold dd
  rw [← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro t _
  ring

private theorem dd_shift (a b : ℕ) (P : ℕ → ℝ) :
    dd (Icc (a + 1) (b + 1)) P = dd (Icc a b) (fun w => P (w + 1)) := by
  let e : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  have he : Icc (a + 1) (b + 1) = (Icc a b).map e := by
    ext w
    simp only [mem_Icc, mem_map, e, Function.Embedding.coeFn_mk]
    constructor
    · intro hw
      exact ⟨w - 1, by omega, by omega⟩
    · rintro ⟨v, hv, rfl⟩
      omega
  unfold dd
  rw [he, sum_map]
  apply sum_congr rfl
  intro w _
  rw [← map_erase, prod_map]
  simp [e]

theorem dd_consecutive (a d : ℕ) (P : ℕ → ℝ) :
    dd (Icc a (a + d)) P * d.factorial = (diff^[d]) P a := by
  induction d generalizing P with
  | zero => simp [dd]
  | succ d ih =>
    have h := dd_recurrence (T := Icc a (a + d.succ)) (a := a) (b := a + d.succ)
      (by simp) (by simp) P
    rw [show (Icc a (a + d.succ)).erase a = Icc (a+1) (a+d+1) by
          ext t; simp only [mem_erase, mem_Icc]; omega,
        show (Icc a (a + d.succ)).erase (a+d.succ) = Icc a (a+d) by
          ext t; simp only [mem_erase, mem_Icc]; omega,
        dd_shift] at h
    have he : dd (Icc a (a+d)) (diff P) =
        ((d : ℝ) + 1) * dd (Icc a (a + d.succ)) P := by
      rw [← show ((a + d.succ : ℕ) : ℝ) - a = (d : ℝ) + 1 by push_cast; ring, ← h]
      simp only [dd, diff, sub_div, sum_sub_distrib]
    rw [Function.iterate_succ_apply, ← ih, he, Nat.factorial_succ]
    push_cast
    ring

/-- Inserting an interior knot writes the old divided difference as a convex
combination of two divided differences on shorter intervals. -/
theorem dd_interpolate {T : Finset ℕ} {a b y : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hy : y ∉ T)
    (P : ℕ → ℝ) :
    ((b : ℝ) - a) * dd T P =
      ((b : ℝ) - y) * dd ((insert y T).erase a) P +
      ((y : ℝ) - a) * dd ((insert y T).erase b) P := by
  have ay := dd_recurrence (T := insert y T) (mem_insert_of_mem ha) (mem_insert_self y T) P
  have by' := dd_recurrence (T := insert y T) (mem_insert_of_mem hb) (mem_insert_self y T) P
  rw [erase_insert hy] at ay by'
  linear_combination -((b : ℝ) - y) * ay - ((y : ℝ) - a) * by'

private theorem abs_convex {a b y A B Z r C : ℝ}
    (hay : a < y) (hyb : y < b) (hr : 0 ≤ r)
    (h : (b - a) * Z = (b - y) * A + (y - a) * B)
    (hA : |A| * r ≤ C) (hB : |B| * r ≤ C) : |Z| * r ≤ C := by
  have ha := sub_nonneg.mpr hay.le
  have hb := sub_nonneg.mpr hyb.le
  have hp := sub_pos.mpr (hay.trans hyb)
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = |(b - a) * Z| * r := by rw [abs_mul, abs_of_pos hp, mul_assoc]
    _ ≤ (|(b - y) * A| + |(y - a) * B|) * r := by
      rw [h]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) hr
    _ = (b - y) * (|A| * r) + (y - a) * (|B| * r) := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, add_mul, mul_assoc, mul_assoc]
    _ ≤ (b - y) * C + (y - a) * C :=
      add_le_add (mul_le_mul_of_nonneg_left hA hb) (mul_le_mul_of_nonneg_left hB ha)
    _ = (b - a) * C := by ring

/-- A uniform bound on order-d forward differences controls arbitrary
divided differences of order d, with the sharp factorial normalization. -/
theorem dd_bound {n d : ℕ} {T : Finset ℕ} (hc : T.card = d+1) (ht : ∀ t ∈ T, t ≤ n)
    {P : ℕ → ℝ} {C : ℝ} (h : ∀ w, w+d ≤ n → |(diff^[d]) P w| ≤ C) :
    |dd T P| * d.factorial ≤ C := by
  suffices loop : ∀ (k a b : ℕ) (U : Finset ℕ), b - a = k → b ≤ n →
      U ⊆ Icc a b → U.card = d + 1 → |dd U P| * d.factorial ≤ C by
    exact loop n 0 n T (by simp) le_rfl (fun t ht' => mem_Icc.mpr ⟨Nat.zero_le _, ht t ht'⟩) hc
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b U hk hb hU hc
    have hab : a ≤ b := by
      have := card_le_card hU
      rw [Nat.card_Icc] at this
      omega
    by_cases he : U = Icc a b
    · subst U
      rw [Nat.card_Icc] at hc
      have hba : b = a + d := by omega
      subst b
      have h' := h a hb
      rw [← dd_consecutive, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ d.factorial by positivity)] at h'
      exact h'
    obtain ⟨y, hy, ny⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hU, he⟩)
    have hlt : a < b := by
      by_contra! hle
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < U.card)
      have := mem_Icc.mp (hU hu)
      have hy' := mem_Icc.mp hy
      exact ny (by rwa [show y = u by omega])
    by_cases ha : a ∈ U
    · by_cases hb' : b ∈ U
      · have hay : a < y := lt_of_le_of_ne (mem_Icc.mp hy).1 (by rintro rfl; contradiction)
        have hyb : y < b := lt_of_le_of_ne (mem_Icc.mp hy).2 (by rintro rfl; contradiction)
        have hsub : insert y U ⊆ Icc a b := insert_subset hy hU
        refine abs_convex (by exact_mod_cast hay : (a : ℝ) < y)
          (by exact_mod_cast hyb : (y : ℝ) < b) (Nat.cast_nonneg _) (dd_interpolate ha hb' ny P) ?_ ?_
        · refine ih _ (show b - (a+1) < k by omega) (a+1) b _ rfl hb ?_ ?_
          · intro t ht'
            obtain ⟨hna,ht''⟩ := mem_erase.mp ht'
            have := mem_Icc.mp (hsub ht'')
            exact mem_Icc.mpr (by omega)
          · rw [card_erase_of_mem (mem_insert_of_mem ha), card_insert_of_notMem ny, hc]
            omega
        · refine ih _ (show (b-1) - a < k by omega) a (b-1) _ rfl (by omega) ?_ ?_
          · intro t ht'
            obtain ⟨hnb,ht''⟩ := mem_erase.mp ht'
            have := mem_Icc.mp (hsub ht'')
            exact mem_Icc.mpr (by omega)
          · rw [card_erase_of_mem (mem_insert_of_mem hb'), card_insert_of_notMem ny, hc]
            omega
      · refine ih _ (show (b-1) - a < k by omega) a (b-1) U rfl (by omega) ?_ hc
        intro t ht'
        have := mem_Icc.mp (hU ht')
        have htb : t ≠ b := by rintro rfl; contradiction
        exact mem_Icc.mpr (by omega)
    · refine ih _ (show b - (a+1) < k by omega) (a+1) b U rfl hb ?_ hc
      intro t ht'
      have := mem_Icc.mp (hU ht')
      have hta : t ≠ a := by rintro rfl; contradiction
      exact mem_Icc.mpr (by omega)

end FourBit.Signed
