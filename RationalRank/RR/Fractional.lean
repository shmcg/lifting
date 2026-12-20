import RR.Load
import CslibFrontier.Foundations.Data.BitString.Support.Equiv
import CslibFrontier.Computability.QueryComplexity.MonotoneBlockSensitivity

/-!
# Fractional monotone block sensitivity

Apply the load lemma to a sequence containing each block with its integer
multiplicity. Rounding down after scaling a real packing then yields the
same bound for arbitrary nonnegative real weights.
-/

namespace RR
open Finset

section Fractional

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Finset ι → Bool} {β : ℕ}

private theorem integral_packing (h : Load f β) (W : Finset ι)
    (m : Finset ι → ℕ) (hs : ∀ B, ¬ Change f W B → m B = 0)
    (N : ℕ) (hm : ∀ i, ∑ B ∈ univ.filter (fun B : Finset ι => i ∈ B), m B ≤ N) :
    ∑ B, m B ≤ β * N := by
  let T := Σ B : Finset ι, Fin (m B)
  let e := (Fintype.equivFin T).symm
  have hcard : Fintype.card T = ∑ B, m B := by
    simp only [T, Fintype.card_sigma, Fintype.card_fin]
  rw [← hcard]
  by_cases hpos : 0 < Fintype.card T
  · have he (j) : Change f W (e j).1 := by
      by_contra hn
      have hlt := (e j).2.isLt
      have hzero := hs _ hn
      omega
    obtain ⟨i, hi⟩ := h W _ (fun j => (e j).1) hpos he
    refine hi.trans (Nat.mul_le_mul_left _ ?_)
    calc
      _ = ∑ z : T, if i ∈ z.1 then (1 : ℕ) else 0 := by
        rw [card_filter]
        exact Equiv.sum_comp e (fun z => if i ∈ z.1 then (1 : ℕ) else 0)
      _ = ∑ B ∈ univ.filter (fun B : Finset ι => i ∈ B), m B := by
        dsimp only [T]
        rw [Fintype.sum_sigma, sum_filter]
        apply sum_congr rfl
        intro B _
        by_cases hiB : i ∈ B <;> simp [hiB]
      _ ≤ N := hm i
  · omega

/-- Every real packing of changes at a fixed base has mass at most the
uniform load bound. This also covers a zero packing on an empty cube. -/
theorem Load.fractional (h : Load f β) (W : Finset ι) (w : Finset ι → ℝ)
    (hw : ∀ B, 0 ≤ w B) (hs : ∀ B, ¬ Change f W B → w B = 0)
    (hm : ∀ i, ∑ B ∈ univ.filter (fun B : Finset ι => i ∈ B), w B ≤ 1) :
    ∑ B, w B ≤ (β : ℝ) := by
  by_contra! hgt
  obtain ⟨N, hN⟩ := exists_nat_gt
    ((Fintype.card (Finset ι) : ℝ) / ((∑ B, w B) - β))
  have hgap := (div_lt_iff₀ (sub_pos.mpr hgt)).mp hN
  let m (B : Finset ι) := ⌊(N : ℝ) * w B⌋₊
  have hs' (B) (hn : ¬ Change f W B) : m B = 0 := by simp [m, hs B hn]
  have hm' (i : ι) : ∑ B ∈ univ.filter (fun B : Finset ι => i ∈ B), m B ≤ N := by
    have hcast : (∑ B ∈ univ.filter (fun B : Finset ι => i ∈ B), (m B : ℝ)) ≤ N := by
      calc
        _ ≤ ∑ B ∈ univ.filter (fun B : Finset ι => i ∈ B), (N : ℝ) * w B :=
          sum_le_sum fun B _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hw B))
        _ ≤ N := by
          rw [← mul_sum]
          exact (mul_le_mul_of_nonneg_left (hm i) (Nat.cast_nonneg N)).trans_eq (mul_one _)
    exact_mod_cast hcast
  have htot : (∑ B, (m B : ℝ)) ≤ β * (N : ℝ) := by
    exact_mod_cast integral_packing h W m hs' N hm'
  have happrox : (N : ℝ) * (∑ B, w B) ≤ (∑ B, (m B : ℝ)) + Fintype.card (Finset ι) := by
    calc
      _ = ∑ B, (N : ℝ) * w B := mul_sum _ _ _
      _ ≤ ∑ B, ((m B : ℝ) + 1) := sum_le_sum fun B _ => (Nat.lt_floor_add_one _).le
      _ = _ := by simp [sum_add_distrib]
  linarith

end Fractional


open Cslib Cslib.BitString Cslib.QueryComplexity

variable {n b : ℕ}

lemma change_iff (f : Finset (Fin n) → Bool) (W B : Finset (Fin n)) :
    Change f W B ↔
      IsMonotoneSensitiveBlock (fun x => f (supportEquiv x)) (supportEquiv.symm W) B := by
  have h := isMonotoneSensitiveBlock_indicator_iff (fun x => f (supportEquiv x)) W B
  change IsMonotoneSensitiveBlock _ (supportEquiv.symm W) B ↔
    Disjoint B W ∧ f (supportEquiv (supportEquiv.symm (W ∪ B))) ≠
      f (supportEquiv (supportEquiv.symm W)) at h
  rw [h, Equiv.apply_symm_apply, Equiv.apply_symm_apply, disjoint_comm]
  rfl

/-- The sequence-based packing bound is equivalent to CSLib's maximum over
finite sets of pairwise disjoint monotone-sensitive blocks. -/
theorem pack_iff (f : Finset (Fin n) → Bool) :
    PackBound f b ↔ monotoneBlockSensitivity (fun x => f (supportEquiv x)) ≤ b := by
  constructor
  · intro h
    refine Finset.sup_le fun x _ => Finset.sup_le fun F hF => ?_
    obtain ⟨hs, hd⟩ := mem_monotoneSensitiveFamilies.mp hF
    let e := F.equivFin.symm
    apply h (supportEquiv x) #F (fun j => (e j).val)
    · intro j
      rw [change_iff, Equiv.symm_apply_apply]
      exact hs _ (e j).property
    · intro i j hij
      exact hd (e i).property (e j).property fun he => hij (e.injective (Subtype.ext he))
  · intro h W k A hs hd
    have hm (i) := (change_iff f W (A i)).mp (hs i)
    have hinj : Function.Injective A := by
      intro i j he
      by_contra hne
      obtain ⟨r, hr⟩ := (hm i).nonempty
      exact disjoint_left.mp (hd hne) hr (he ▸ hr)
    have hF : IsMonotoneSensitiveFamily (fun x => f (supportEquiv x))
        (supportEquiv.symm W) (univ.image A) := by
      constructor
      · intro B hB
        obtain ⟨i, _, rfl⟩ := mem_image.mp hB
        exact hm i
      · intro P hP Q hQ hpq
        obtain ⟨i, _, rfl⟩ := mem_image.mp hP
        obtain ⟨j, _, rfl⟩ := mem_image.mp hQ
        exact hd (fun he => hpq (congrArg A he))
    simpa only [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] using
      (card_le_monotoneBlockSensitivity hF).trans h

/-- Quadratic bound on fractional monotone block sensitivity, with arbitrary
real weights and no dependence on the number of coordinates. -/
theorem fractionalMonotoneBlockSensitivity_le_quadratic (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity f ≤ 64 * (monotoneBlockSensitivity f + 1 : ℝ)^2 := by
  let g : Finset (Fin n) → Bool := fun W => f (supportEquiv.symm W)
  have he : (fun x => g (supportEquiv x)) = f := by
    funext x
    exact congrArg f (Equiv.symm_apply_apply _ _)
  have hp : PackBound g (monotoneBlockSensitivity f) := by rw [pack_iff, he]
  refine Finset.sup'_le _ _ fun x _ => fractionalMonotoneBlockSensitivityAt_le_iff.mpr ?_
  intro w hw
  have hs (B) (hn : ¬ Change g (supportEquiv x) B) : w B = 0 := by
    rw [change_iff, he, Equiv.symm_apply_apply] at hn
    exact hw.2.1 B hn
  have h := (load_of_pack hp).fractional (supportEquiv x) w hw.1 hs hw.2.2
  push_cast at h
  exact h


/-- Integer frequency bounds are exactly the integer upper bounds on
CSLib's fractional monotone block sensitivity. -/
theorem load_iff (f : Finset (Fin n) → Bool) :
    Load f b ↔ fractionalMonotoneBlockSensitivity (fun x => f (supportEquiv x)) ≤ (b : ℝ) := by
  let g : BooleanFunction n := fun x => f (supportEquiv x)
  constructor
  · intro h
    refine Finset.sup'_le _ _ fun x _ => fractionalMonotoneBlockSensitivityAt_le_iff.mpr ?_
    intro w hw
    apply h.fractional (supportEquiv x) w hw.1 _ hw.2.2
    intro B hn
    rw [change_iff, Equiv.symm_apply_apply] at hn
    exact hw.2.1 B hn
  intro h W k A hk ha
  let freq := fun j : Fin n => (univ.filter fun i => j ∈ A i).card
  have hne : (A ⟨0, hk⟩).Nonempty := ((change_iff f W _).mp (ha _)).nonempty
  obtain ⟨r,hr⟩ := hne
  obtain ⟨j,_,hj⟩ := exists_max_image univ freq ⟨r,mem_univ _⟩
  have hpos : 0 < freq j :=
    lt_of_lt_of_le (card_pos.mpr ⟨⟨0,hk⟩,mem_filter.mpr ⟨mem_univ _,hr⟩⟩) (hj r (mem_univ _))
  have hreal : (0:ℝ) < freq j := by exact_mod_cast hpos
  let w (B : Finset (Fin n)) := (∑ i, if B = A i then (1:ℝ) else 0) / (freq j : ℝ)
  have mass (s : Finset (Finset (Fin n))) :
      ∑ B ∈ s, w B = ((univ.filter fun i => A i ∈ s).card : ℝ) / freq j := by
    unfold w
    rw [← sum_div, sum_comm, card_filter]
    simp
  have hp : IsMonotoneFractionalPacking g (supportEquiv.symm W) w := by
    refine ⟨fun B => by unfold w; positivity, ?_, ?_⟩
    · intro B hb
      have hB (i) : B ≠ A i := fun he => hb (he.symm ▸ (change_iff f W _).mp (ha i))
      simp [w,hB]
    · intro i
      rw [mass,div_le_iff₀ hreal, one_mul]
      simp only [mem_filter,mem_univ,true_and]
      exact_mod_cast hj i (mem_univ _)
  have htotal := (sum_le_fractionalMonotoneBlockSensitivityAt hp).trans
    ((fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivity _ _).trans h)
  rw [mass, div_le_iff₀ hreal] at htotal
  simp only [mem_univ, filter_true, card_univ, Fintype.card_fin] at htotal
  exact ⟨j, by exact_mod_cast htotal⟩
end RR
