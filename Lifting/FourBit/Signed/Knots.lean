module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.NormNum

/-!
# Alternating prescribed Hamming layers

A contiguous subsequence of alternating knots also alternates. Grouping
weights into nine intervals therefore retains enough alternations for the
block simulation. The offset can vary even when the final interval is short.
-/

@[expose] public section
noncomputable section
namespace FourBit.Signed
open Finset

/-- The last prescribed sign fixes all earlier ones in reverse order. -/
def alternates (f : ℕ → ℝ) (T : Finset ℕ) : Prop :=
  ∃ σ : ℝ, |σ| = 1 ∧ ∀ t ∈ T, f t = σ * (-1 : ℝ) ^ (T.filter (fun u => t < u)).card

/-- The sign of a Lagrange denominator records the number of larger knots. -/
theorem alternates.sign {f : ℕ → ℝ} {T : Finset ℕ} (hf : alternates f T) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ t ∈ T,
      f t = σ * (∏ u ∈ T.erase t, ((t:ℝ)-u)) / |∏ u ∈ T.erase t, ((t:ℝ)-u)| := by
  obtain ⟨σ, hs, he⟩ := hf
  refine ⟨σ, hs, fun t ht => ?_⟩
  rw [he t ht, mul_div_assoc, abs_prod, ← prod_div_distrib]
  congr 1
  have eq : T.filter (fun u => t < u) = (T.erase t).filter (fun u => t < u) := by
    rw [filter_erase, erase_eq_of_notMem (by simp)]
  rw [eq, ← prod_const, prod_filter]
  apply prod_congr rfl
  intro u hu
  by_cases h : t < u
  · have hu' : (t : ℝ) - u < 0 := sub_neg.mpr (by exact_mod_cast h)
    rw [ite_eq_left h, abs_of_neg hu', div_neg_eq_neg_div, div_self hu'.ne]
  · have hu' : 0 < (t : ℝ) - u :=
      sub_pos.mpr (by exact_mod_cast (lt_of_le_of_ne (not_lt.mp h) (mem_erase.mp hu).1))
    rw [ite_eq_right h, abs_of_pos hu', div_self hu'.ne']

private theorem alternates.block {f : ℕ → ℝ} {T : Finset ℕ} (hf : alternates f T)
    (g : ℕ → ℕ) (hg : Monotone g) (i : ℕ) :
    alternates f (T.filter (fun t => g t = i)) := by
  obtain ⟨σ, hs, he⟩ := hf
  let B := T.filter (fun t => g t = i)
  let H := T.filter (fun t => i < g t)
  refine ⟨σ * (-1 : ℝ)^H.card, by simp [abs_mul, abs_pow, hs], ?_⟩
  intro t ht
  obtain ⟨ht',hgt⟩ := mem_filter.mp ht
  have hd : Disjoint H (B.filter (fun u => t < u)) := by
    refine disjoint_left.mpr (fun u hu hv => ?_)
    have hi : i < g u := (mem_filter.mp hu).2
    have hj : g u = i := (mem_filter.mp (mem_filter.mp hv).1).2
    exact hi.ne hj.symm
  have eq : T.filter (fun u => t < u) = H ∪ B.filter (fun u => t < u) := by
    ext u
    simp only [mem_filter, mem_union, B, H]
    constructor
    · rintro ⟨hu,h⟩
      have hg' := hg h.le
      rcases lt_or_eq_of_le (hgt ▸ hg' : i ≤ g u) with h'|h'
      · exact Or.inl ⟨hu,h'⟩
      · exact Or.inr ⟨⟨hu,h'.symm⟩,h⟩
    · rintro (⟨hu,h⟩ | ⟨⟨hu,_⟩,h⟩)
      · exact ⟨hu, lt_of_not_ge (fun h' => h.not_ge ((hg h').trans_eq hgt))⟩
      · exact ⟨hu,h⟩
  rw [he t ht', eq, card_union_of_disjoint hd, pow_add, mul_assoc]

private theorem shift_knots {f : ℕ → ℝ} {B : Finset ℕ} {a : ℕ}
    (hf : alternates f B) (ha : ∀ t ∈ B, a ≤ t) :
    (B.image (fun t => t - a)).card = B.card ∧
      alternates (fun w => f (a + w)) (B.image (fun t => t - a)) := by
  have hinj : Set.InjOn (fun t => t - a) (B : Set ℕ) := by
    intro t ht u hu he
    exact (Nat.add_sub_of_le (ha t ht)).symm.trans
      ((congrArg (a + ·) he).trans (Nat.add_sub_of_le (ha u hu)))
  obtain ⟨σ, hs, he⟩ := hf
  refine ⟨card_image_of_injOn hinj, σ, hs, ?_⟩
  intro w hw
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hw
  have hat := ha t ht
  have eq : B.filter (fun u => t - a < u - a) = B.filter (fun u => t < u) := by
    simp only [Nat.sub_lt_sub_iff_right hat]
  dsimp only
  rw [Nat.add_sub_of_le hat, he t ht, filter_image]
  rw [eq,
    card_image_of_injOn (hinj.mono (show (↑(B.filter (fun u => t < u)) : Set ℕ) ⊆ B from
      fun u hu => (mem_filter.mp hu).1))]

/-- At least one of nine consecutive intervals contains enough prescribed
layers. Extend that interval to exactly ⌊n/9⌋ + 1 weights, then shift to zero. -/
theorem short_interval {n d : ℕ} {T : Finset ℕ} {f : ℕ → ℝ}
    (hc : T.card = d+1) (ht : ∀ t ∈ T, t ≤ n) (hf : alternates f T) :
    ∃ (a : ℕ) (S : Finset ℕ), a + n/9 ≤ n ∧ d/9+1 ≤ S.card ∧
      (∀ t ∈ S, t ≤ n/9) ∧ alternates (fun w => f (a+w)) S := by
  let m := n / 9
  let g := fun t : ℕ => t / (m+1)
  have hg : Monotone g := fun _ _ he => Nat.div_le_div_right he
  have hg' : Set.MapsTo g (T : Set ℕ) (range 9 : Finset ℕ) := by
    intro t ht'
    apply mem_range.mpr
    have := ht t ht'
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mpr
    unfold m
    omega
  have hh : (∑ _i ∈ range 9, d/9) < ∑ i ∈ range 9, (T.filter (fun t => g t = i)).card := by
    rw [← card_eq_sum_card_fiberwise hg', hc, sum_const, card_range, smul_eq_mul]
    omega
  obtain ⟨i, _, hi⟩ := exists_lt_of_sum_lt hh
  let B := T.filter (fun t => g t = i)
  let a := min (i * (m+1)) (n - m)
  have bounds (t) (ht' : t ∈ B) : a ≤ t ∧ t ≤ a + m := by
    obtain ⟨htT, htq⟩ := mem_filter.mp ht'
    have h₁ : i * (m+1) ≤ t := (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mp htq.ge
    have h₂ : t < (i+1) * (m+1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mp
      (lt_of_eq_of_lt htq (Nat.lt_succ_self i))
    rw [add_mul, one_mul] at h₂
    have := ht t htT
    unfold a
    omega
  obtain ⟨hsize,hf'⟩ := shift_knots (hf.block g hg i) (fun t ht' => (bounds t ht').1)
  refine ⟨a, B.image (fun t => t - a), ?_, ?_, ?_, hf'⟩
  · change a + m ≤ n
    have hm : m ≤ n := by unfold m; omega
    unfold a
    omega
  · rw [hsize]
    exact hi
  · intro w hw
    obtain ⟨t, ht', rfl⟩ := mem_image.mp hw
    have := (bounds t ht').2
    change t - a ≤ m
    omega

end FourBit.Signed
