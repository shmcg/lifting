import PCProof.PCHoles

/-!
# Averaging the Hamming-ball sample bound over the center

The small ball counts once per center. Each hole contributes exactly
one large ball over all centers. The inequality is stated after
multiplication by the cube size to avoid division.
-/

namespace PCAll
open Finset
open scoped Classical
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
variable {L D r : ℕ}

private def differences (c : I → Bool) : (I → Bool) ≃ Finset I where
  toFun := changed c
  invFun S i := if i ∈ S then !c i else c i
  left_inv z := by
    funext i
    by_cases h : z i = c i
    · simp [changed,h]
    · simp [changed,Bool.eq_not_of_ne h]
  right_inv S := by
    ext i
    by_cases h : i ∈ S <;> simp [changed,h]

/-- Volume with an offset. Offset greater than L gives the empty sum. -/
def volume (I : Type) [Fintype I] [DecidableEq I] (L a : ℕ) : ℕ :=
  ∑ S : Finset I, if S.card + a ≤ L then 1 else 0

private theorem volume_eq (c : I → Bool) (a : ℕ) :
    (∑ z, if (changed c z).card + a ≤ L then 1 else 0) = volume I L a :=
  (differences c).sum_comp (fun S => if S.card + a ≤ L then (1 : ℕ) else 0)

theorem average_samples (H : Set (I → Bool)) (a : ℕ) :
    ∑ c, (samples c H L a).card ≤
      2^(Fintype.card I) * volume I L a + H.ncard * volume I L 0 := by
  have hh (z : I → Bool) : (∑ c, if z ∈ H then
      (if (changed c z).card ≤ L then 1 else 0) else 0) =
      if z ∈ H then volume I L 0 else 0 := by
    have hc (c : I → Bool) : changed c z = changed z c := by
      ext i
      simp [changed,ne_comm]
    by_cases h : z ∈ H
    · simpa only [h,if_true,hc,add_zero] using volume_eq (L := L) z 0
    · simp [h]
  have small (c : I → Bool) : (samples c H L a).card ≤
      volume I L a + ∑ z, if z ∈ H then
        (if (changed c z).card ≤ L then 1 else 0) else 0 := by
    rw [← volume_eq c,← sum_add_distrib,samples,card_filter]
    apply sum_le_sum
    intro z _
    by_cases h : z ∈ H <;> simp only [h, if_true, if_false, and_true, and_false, or_false] <;> split_ifs <;> omega
  apply (sum_le_sum (s := univ) (fun c _ => small c)).trans
  rw [sum_add_distrib,sum_comm]
  simp_rw [hh]
  rw [← sum_filter,show (univ.filter fun z => z ∈ H) = H.toFinset by ext; simp]
  simp [Set.ncard_eq_toFinset_card']

theorem volume_eq_choose (a : ℕ) :
    volume I L a = ∑ j ∈ range (L+1),
      if j+a ≤ L then (Fintype.card I).choose j else 0 := by
  unfold volume
  rw [← card_filter]
  have h : ∀ S ∈ (univ.filter (fun S : Finset I => S.card + a ≤ L)), S.card ∈ range (L+1) :=
    fun S hS => mem_range.mpr (by have := (mem_filter.mp hS).2; omega)
  have H := sum_fiberwise_of_maps_to h (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at H
  rw [← H]
  apply sum_congr rfl
  intro j _
  split
  next hj =>
    rw [← card_univ,← card_powersetCard]
    congr 1
    ext S
    simp only [mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
    omega
  next hj =>
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro S hS
    simp only [mem_filter,mem_univ,true_and] at hS
    omega

theorem average_dimension (H : Set (I → Bool)) (A : Set (Term I))
    (V : Submodule K ((I → Bool) → K))
    (hd : 2*r ≤ D) (width : ∀ p ∈ A, p.1.card ≤ r)
    (support : ∀ f ∈ V, ∀ z, f z ≠ 0 → z ∉ H → ∃ p ∈ A, Fits p z)
    (high : ∀ f ∈ V, ∀ p : Term I, p.1.card + L < Fintype.card I → difference f p = 0)
    (low : ∀ f ∈ V, LocalZeros (Fintype.card I - L + D - r) A f) :
    2^(Fintype.card I) * Module.finrank K V ≤
      2^(Fintype.card I) * volume I L (D - 2*r + 1) + H.ncard * volume I L 0 := by
  have h := sum_le_sum (s := univ) (fun c _ =>
    sample_dimension c H A V hd width support high low)
  exact (by simpa using h : 2^(Fintype.card I) * Module.finrank K V ≤
      ∑ c, (samples c H L (D - 2*r + 1)).card).trans (average_samples H _)

end
end PCAll
