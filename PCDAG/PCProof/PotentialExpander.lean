import PCProof.PotentialGrowth
import PCProof.WalshTransform
import Mathlib.Tactic.Positivity

/-!
An explicit expander built from four binary shears and four translations.
The energy on the Fourier side controls nonzero frequencies:
the two shears give disjoint images away from the top frequencies, and
the translations change sign for every top frequency.
-/
namespace PCL.Walsh
open Finset

variable {n : ℕ}

lemma pair_high_aux (x : W n) (hz : height x ≠ 0) (hx : ¬ height x + 2 ≤ n) :
    ∃ c : Bool, dot (top c) x ≠ 0 := by
  obtain ⟨i,hi,hv⟩ := height_hit (Nat.pos_of_ne_zero hz)
  have hci : ∃ c, i.val + gap c = n := by
    by_cases he : i.val + 1 = n
    · exact ⟨false, he⟩
    · exact ⟨true, by change i.val + 2 = n; omega⟩
  obtain ⟨c,hc⟩ := hci
  have ht : top c = unit i := by
    funext j
    have hiff : j.val + gap c = n ↔ i = j := by
      rw [Fin.ext_iff]; omega
    simp [top, unit, hiff]
  exact ⟨c, by simpa [ht, dot, unit] using hi⟩

lemma pair_high (w : V n) (hw : w ≠ 0) (hs : ¬ small w) :
    ∃ s c, pair (delta s c) w ≠ 0 := by
  have h : (height w.1 ≠ 0 ∧ ¬ height w.1 + 2 ≤ n) ∨
      (height w.2 ≠ 0 ∧ ¬ height w.2 + 2 ≤ n) := by
    have hp : height w.1 ≠ 0 ∨ height w.2 ≠ 0 := by
      by_contra! hz
      exact hw (Prod.ext (height_zero hz.1) (height_zero hz.2))
    have hhs : ¬(height w.1 + 2 ≤ n ∧ height w.2 + 2 ≤ n) := fun h => hs ⟨hw,h⟩
    omega
  rcases h with h|h
  · obtain ⟨c,hc⟩ := pair_high_aux w.1 h.1 h.2
    exact ⟨true,c, by simpa [delta,pair,dot] using hc⟩
  · obtain ⟨c,hc⟩ := pair_high_aux w.2 h.1 h.2
    exact ⟨false,c, by simpa [delta,pair,dot] using hc⟩

def mass (f : V n → ℚ) (w : V n) : ℚ := if w = 0 then 0 else walsh f w ^ 2

def energy (f : V n → ℚ) (w : V n) (a : Act) : ℚ :=
  walsh (fun x => f x - f (move a x)) w ^ 2

lemma local_gap (f : V n → ℚ) (w : V n) :
    6 * mass f w ≤
    4 * (∑ c : Bool, if small w then walsh f (grow w c)^2 else 0) +
    12 * (∑ a : Act, energy f w a) := by
  have he0 (a : Act) : 0 ≤ energy f w a := sq_nonneg _
  by_cases hs : small w
  · have h0 (c : Bool) :
        3 * (walsh f w)^2 ≤ 4 * (walsh f (grow w c))^2 + 12 * energy f w (false,side w,c) := by
      rw [energy, walsh_shear, grow]
      linarith [sq_nonneg (3 * walsh f w - 4 * walsh f (shear (side w) c w))]
    have h1 : (∑ c : Bool, energy f w (false,side w,c)) ≤ ∑ a : Act, energy f w a := by
      let e : Bool ↪ Act := ⟨fun c => (false,side w,c), by simp [Function.Injective]⟩
      have hh : ∑ c : Bool, energy f w (false,side w,c) =
          ∑ a ∈ univ.map e, energy f w a := by rw [sum_map]; rfl
      rw [hh]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => he0 a)
    simp only [if_pos hs, mass, if_neg hs.1, Fintype.sum_bool] at h1 ⊢
    linarith [h0 true, h0 false]
  · simp only [if_neg hs, sum_const_zero, mul_zero, zero_add]
    by_cases hw : w = 0
    · rw [mass, if_pos hw, mul_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun a _ => he0 a)
    obtain ⟨s,c,h⟩ := pair_high w hw hs
    have hs1 : energy f w (true,s,c) ≤ ∑ a : Act, energy f w a :=
      single_le_sum (fun a _ => he0 a) (mem_univ _)
    rw [mass, if_neg hw]
    rw [energy, walsh_translate, TS.sign, if_neg h] at hs1
    linarith [sq_nonneg (walsh f w)]

lemma mass_image (f : V n → ℚ) :
    (∑ w : V n, ∑ c : Bool, if small w then walsh f (grow w c)^2 else 0)
        ≤ ∑ w : V n, mass f w := by
  let S := univ.filter (fun p : V n × Bool => small p.1)
  let e : V n × Bool → V n := fun p => grow p.1 p.2
  have he : Set.InjOn e ↑S := by
    intro p hp q hq h
    have hpair := grow_inj p.1 q.1 (mem_filter.mp hp).2 (mem_filter.mp hq).2 p.2 q.2 h
    exact Prod.ext hpair.1 hpair.2
  calc
    _ = ∑ p ∈ S, (walsh f (e p))^2 := by
      unfold S; rw [sum_filter]; symm; rw [Fintype.sum_prod_type]
    _ = ∑ a ∈ S.image e, mass f a := by
      rw [sum_image he]
      exact sum_congr rfl fun p hp => (if_neg (grow_nz p.1 (mem_filter.mp hp).2 p.2)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
      intro w _ _
      unfold mass
      split <;> positivity)

theorem gap_bound (n : ℕ) (f : V n → ℚ) :
    (∑ w : V n, if w = 0 then 0 else walsh f w ^ 2) ≤
       6 * ∑ a : Act, ∑ w : V n, (walsh (fun x => f x - f (move a x)) w)^2 := by
  change (∑ w, mass f w) ≤ 6 * ∑ a, ∑ w, energy f w a
  have h := sum_le_sum (s := univ) (fun w _ => local_gap f w)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h
  rw [sum_comm (s := (univ : Finset Act))]
  linarith [mass_image f]

end PCL.Walsh

