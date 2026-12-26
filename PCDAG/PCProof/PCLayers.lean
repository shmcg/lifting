import PCProof.PCAverage

/-!
# From dimension bounds to the mass of witness supports

Layer L has weight (2/3)^N (1/2)^L under independent one-third
sampling. Summing the volume estimate over all layers costs a factor
of at most two, even for the contribution of holes.
-/

namespace PCAll
open Finset
open scoped Classical
noncomputable section

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
variable {D r : ℕ}

private theorem tail (n k : ℕ) :
    (∑ j ∈ range n, if k ≤ j then (1/2 : ℝ)^j else 0) ≤ 2 * (1/2 : ℝ)^k := by
  have half (t : ℕ) : ∑ j ∈ range t, (1/2 : ℝ)^j = 2 - 2 * (1/2 : ℝ)^t := by
    induction t with
    | zero => simp
    | succ t ih => rw [sum_range_succ,ih,pow_succ]; ring
  by_cases hk : k ≤ n
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [sum_range_add,sum_eq_zero (s := range k),zero_add]
    · simp only [Nat.le_add_right,if_true,pow_add,← mul_sum,half]
      have h : 0 ≤ (1/2 : ℝ)^k * (1/2 : ℝ)^m := by positivity
      linarith
    · intro i hi
      exact if_neg (not_le.mpr (mem_range.mp hi))
  · rw [sum_eq_zero]
    · positivity
    · intro i hi
      exact if_neg (by have := mem_range.mp hi; omega)

private theorem totalVolume (a : ℕ) :
    (∑ L ∈ range (Fintype.card I + 1), (volume I L a : ℝ) * (1/2 : ℝ)^L) ≤
      2 * (1/2 : ℝ)^a * (3/2 : ℝ)^(Fintype.card I) := by
  simp only [volume,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  have hall : ∑ S : Finset I, (1/2 : ℝ)^S.card = (3/2 : ℝ)^(Fintype.card I) := by
    have h := prod_one_add (f := fun _ : I => (1/2 : ℝ)) univ
    rw [powerset_univ] at h
    simpa only [prod_const,card_univ,show (1 : ℝ) + 1/2 = 3/2 by norm_num] using h.symm
  rw [← hall,mul_sum]
  apply sum_le_sum
  intro S _
  apply (tail _ _).trans
  rw [pow_add]
  exact le_of_eq (by ring)

def layerWeight (n L : ℕ) : ℝ := (2/3 : ℝ)^n * (1/2 : ℝ)^L

theorem sum_layers (H : Set (I → Bool)) (a : ℕ) (count : ℕ → ℕ)
    (bound : ∀ L ≤ Fintype.card I, 2^(Fintype.card I) * count L ≤
      2^(Fintype.card I) * volume I L a + H.ncard * volume I L 0) :
    (∑ L ∈ range (Fintype.card I + 1), (count L : ℝ) * layerWeight (Fintype.card I) L)
      ≤ 2 * ((1/2 : ℝ)^a + H.ncard / (2:ℝ)^(Fintype.card I)) := by
  let n := Fintype.card I
  let δ : ℝ := H.ncard / (2:ℝ)^n
  have hd : 0 ≤ δ := by unfold δ; positivity
  have hb (L : ℕ) (hL : L ∈ range (n+1)) :
      (count L : ℝ) ≤ volume I L a + δ * volume I L 0 := by
    have h : (2:ℝ)^n * count L ≤ (2:ℝ)^n * volume I L a + H.ncard * (volume I L 0 : ℝ) :=
      by exact_mod_cast bound L (Nat.le_of_lt_succ (mem_range.mp hL))
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^n by positivity)
    rw [mul_add,← mul_assoc,show (2:ℝ)^n * δ = H.ncard by unfold δ; field_simp]
    exact h
  have total (b : ℕ) :
      (∑ L ∈ range (n+1), (volume I L b : ℝ) * layerWeight n L) ≤ 2 * (1/2:ℝ)^b := by
    simp only [layerWeight,mul_left_comm (volume I _ _ : ℝ) ((2/3:ℝ)^n),← mul_sum]
    apply (mul_le_mul_of_nonneg_left (totalVolume (I := I) b) (by positivity : 0 ≤ (2/3:ℝ)^n)).trans
    change (2/3:ℝ)^n * (2 * (1/2:ℝ)^b * (3/2:ℝ)^n) ≤ _
    rw [mul_left_comm,← mul_pow,show (2/3:ℝ) * (3/2) = 1 by norm_num,one_pow,mul_one]
  calc
    _ ≤ ∑ L ∈ range (n+1), ((volume I L a : ℝ) + δ * volume I L 0) * layerWeight n L :=
      sum_le_sum (fun L hL => mul_le_mul_of_nonneg_right (hb L hL) (by unfold layerWeight; positivity))
    _ ≤ 2 * (1/2 : ℝ)^a + δ * (2 * (1/2 : ℝ)^0) := by
      simp only [add_mul,mul_assoc δ,sum_add_distrib,← mul_sum]
      exact add_le_add (total a) (mul_le_mul_of_nonneg_left (total 0) hd)
    _ = _ := by unfold δ n; ring

/-- For every layer use a space that has one independent function per
witness superset. The hypotheses concern that space, not any particular
choice of basis. -/
theorem layer_mass (H : Set (I → Bool)) (A : Set (Term I))
    (event : Finset (Finset I)) (V : ℕ → Submodule K ((I → Bool) → K))
    (hd : 2*r ≤ D) (width : ∀ p ∈ A, p.1.card ≤ r)
    (size : ∀ L ≤ Fintype.card I, (event.filter (fun S => S.card = L)).card ≤
      Module.finrank K (V L))
    (support : ∀ L ≤ Fintype.card I, ∀ f ∈ V L, ∀ z, f z ≠ 0 → z ∉ H → ∃ p ∈ A, Fits p z)
    (high : ∀ L ≤ Fintype.card I, ∀ f ∈ V L, ∀ p : Term I, p.1.card + L < Fintype.card I →
      difference f p = 0)
    (low : ∀ L ≤ Fintype.card I, ∀ f ∈ V L, LocalZeros (Fintype.card I - L + D - r) A f) :
    (∑ S ∈ event, layerWeight (Fintype.card I) S.card) ≤
      2 * ((1/2 : ℝ)^(D - 2*r + 1) + H.ncard / (2:ℝ)^(Fintype.card I)) := by
  have hm : ∀ S ∈ event, S.card ∈ range (Fintype.card I + 1) :=
    fun S _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  rw [← sum_fiberwise_of_maps_to hm]
  apply le_trans _ (sum_layers H (D - 2*r + 1) (fun L => Module.finrank K (V L))
    (fun L h => average_dimension H A (V L) hd width (support L h) (high L h) (low L h)))
  apply sum_le_sum
  intro L hL
  calc
    _ = ∑ _S ∈ event.filter (fun S => S.card = L), layerWeight (Fintype.card I) L := by
      apply sum_congr rfl
      intro S hS
      rw [(mem_filter.mp hS).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hs := size L (Nat.le_of_lt_succ (mem_range.mp hL))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by unfold layerWeight; positivity)

/-- Coupling transfer with conditional inclusion probability at least
8^(-r). The finite joint law is written without dividing by zero for
read sets of zero probability. -/
theorem charge_bad {X : Type} [Fintype X] (p : X → Finset I → ℝ)
    (event : Finset (Finset I)) (bad : Finset X)
    (hp : ∀ x S, 0 ≤ p x S)
    (law : ∀ S, ∑ x, p x S = layerWeight (Fintype.card I) S.card)
    (charge : ∀ x ∈ bad, ∃ U : Finset I,
      (∀ S, U ⊆ S → S ∈ event) ∧
      (∑ S, p x S) ≤ (8:ℝ)^r * ∑ S ∈ univ.filter (fun S => U ⊆ S), p x S) :
    (∑ x ∈ bad, ∑ S, p x S) ≤ (8:ℝ)^r * ∑ S ∈ event, layerWeight (Fintype.card I) S.card := by
  calc
    _ ≤ ∑ x ∈ bad, (8:ℝ)^r * ∑ S ∈ event, p x S := by
      apply sum_le_sum
      intro x hx
      obtain ⟨U,hu,he⟩ := charge x hx
      exact he.trans (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (fun S hS => hu S (mem_filter.mp hS).2)
          (fun S _ _ => hp x S)) (by positivity))
    _ ≤ _ := by
      rw [← mul_sum,sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro S _
      rw [← law]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hp x S)

end
end PCAll
