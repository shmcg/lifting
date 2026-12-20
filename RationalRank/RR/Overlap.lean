import RR.Separate
import RR.Extension
import RR.Pulse

/-!
# Many overlapping maximal Fourier supports

Assign a flag to each support, allowing repetitions. At a maximum of |U|
each support allows a change that kills U. To combine these changes on
a shared coordinate, apply a bounded polynomial to the number of active
flags requesting that change. Its degree is at most four times the square
root of the largest overlap. Multilinear extension then gives a bounded
polynomial vanishing at every singleton flag.
-/

namespace RR
open Finset Cslib Cslib.BitString

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  {d a u : ℕ}

omit [Fintype α] in
/-- Evaluate a bounded pulse on the weight of the flags in S. -/
private theorem flagPulse (S : Finset α) (hS : #S ≤ u)
    (q : Polynomial ℝ) (hq : q.natDegree ≤ a) (h0 : q.eval 0 = 0)
    (h1 : q.eval 1 = 1) (hb : ∀ t : ℝ, 0 ≤ t → t ≤ u → q.eval t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p : (α → Bool) → ℝ, p ∈ lowDegree ℝ α a ∧
      (∀ z, p z ∈ Set.Icc (0 : ℝ) 1) ∧ p (fun _ => false) = 0 ∧
      ∀ s : α, p (fun j => decide (j = s)) = if s ∈ S then 1 else 0 := by
  let φ : (α → Bool) → S → Bool := fun z i => z i.val
  refine ⟨fun z => q.eval (weight (φ z) : ℝ), ?_, ?_, ?_, ?_⟩
  · exact lowDegree_mono hq (comp_mem_lowDegree (φ := φ)
      (fun i => bitVal_mem_lowDegree i.val) (eval_weight_mem_lowDegree q))
  · intro z
    apply hb _ (Nat.cast_nonneg _)
    exact_mod_cast (weight_le (φ z)).trans (by rwa [Fintype.card_coe])
  · simpa [weight, φ] using h0
  · intro s
    by_cases hs : s ∈ S
    · have he : ({i : S | decide (i.val = s) = true} : Finset S) = {⟨s, hs⟩} := by
        ext i
        simp [Subtype.ext_iff]
      simpa only [weight, φ, he, card_singleton, Nat.cast_one, ite_eq_left hs] using h1
    · have hn (i : S) : i.val ≠ s := fun h => hs (h ▸ i.property)
      simpa [weight, φ, hs, hn] using h0

/-- A coordinate is complemented when its initial value is true. -/
private theorem combine (b : Bool) (y : α → Bool)
    (hS : #{s | y s ≠ b} ≤ u)
    (q : Polynomial ℝ) (hq : q.natDegree ≤ a) (h0 : q.eval 0 = 0)
    (h1 : q.eval 1 = 1) (hb : ∀ t : ℝ, 0 ≤ t → t ≤ u → q.eval t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p : (α → Bool) → ℝ, p ∈ lowDegree ℝ α a ∧
      (∀ z, p z ∈ Set.Icc (0 : ℝ) 1) ∧ p (fun _ => false) = bitVal ℝ b ∧
      ∀ s : α, p (fun j => decide (j = s)) = bitVal ℝ (y s) := by
  obtain ⟨p, hp, hbound, hz, he⟩ := flagPulse _ hS q hq h0 h1 hb
  cases b
  · refine ⟨p, hp, hbound, by simpa using hz, ?_⟩
    intro s
    rw [he]
    cases hy : y s <;> simp [hy]
  · refine ⟨1 - p, one_sub_mem_lowDegree hp, ?_, by simp [hz], ?_⟩
    · intro z
      simp only [Pi.sub_apply, Pi.one_apply, Set.mem_Icc]
      exact ⟨sub_nonneg.mpr (hbound z).2, sub_le_self _ (hbound z).1⟩
    · intro s
      rw [Pi.sub_apply, he]
      cases hy : y s <;> simp [hy]

/-- A family of maximal Fourier supports of V with maximum incidence u
has size at most 32 d² u, where d bounds the degree of U. -/
theorem overlap {U V : (ι → Bool) → ℝ} (hU : U ∈ lowDegree ℝ ι d)
    (hd : ∀ x, U x * V x = 0) (h0 : U (fun _ => false) ≠ 0) (A : α → Finset ι)
    (hm : ∀ s, fourierCoeff V (A s) ≠ 0 ∧ ∀ T, A s ⊂ T → fourierCoeff V T = 0)
    (hu : 0 < u) (hfreq : ∀ i, (univ.filter (fun s => i ∈ A s)).card ≤ u) :
    Fintype.card α ≤ 32 * d ^ 2 * u := by
  obtain ⟨x, -, hx⟩ := exists_max_image univ (fun z => |U z|) univ_nonempty
  have hx0 : U x ≠ 0 := abs_pos.mp ((abs_pos.mpr h0).trans_le (hx _ (mem_univ _)))
  have hh (s : α) : ∃ y, (∀ i, i ∉ A s → y i = x i) ∧ U y = 0 := by
    obtain ⟨y, hy, hy'⟩ :=
      exists_ne_zero_on_face_of_fourierCoeff_maximal _ V (hm s).1 (hm s).2 x
    exact ⟨y, hy, (mul_eq_zero.mp (hd y)).resolve_right hy'⟩
  choose y hy hz using hh
  obtain ⟨a, q, ha, hq, hq0, hq1, hqb⟩ := pulse u hu
  have hcount (i : ι) : #{s | y s i ≠ x i} ≤ u := by
    refine le_trans (card_le_card ?_) (hfreq i)
    intro s hs
    exact mem_filter.mpr ⟨mem_univ _,
      by_contra fun h => (mem_filter.mp hs).2 (hy s i h)⟩
  choose p hp hb hp0 hp1 using
    fun i => combine (x i) (fun s => y s i) (hcount i) q hq hq0 hq1 hqb
  obtain ⟨F, hF, he, hbound⟩ := extend hU p hp hb
  have hF0 := he (fun _ => false) x hp0
  have hmax (z : α → Bool) : |F z| ≤ |F (fun _ => false)| := by
    rw [hF0]
    exact hbound _ (fun w => hx w (mem_univ _)) z
  have h1 (s : α) : F (fun j => decide (j = s)) = 0 :=
    (he _ (y s) (fun i => hp1 i s)).trans (hz s)
  calc
    _ ≤ 2 * (d * a)^2 := neighbors hF hmax (hF0 ▸ hx0) h1
    _ = 2 * d^2 * a^2 := by ring
    _ ≤ 2 * d^2 * (16 * u) := Nat.mul_le_mul_left _ ha
    _ = 32 * d^2 * u := by ring

end RR
