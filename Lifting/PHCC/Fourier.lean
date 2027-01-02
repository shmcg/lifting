module

public import Lifting.PHCC.Influence
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Counting odd intersections and computing the Walsh expression for sensitivity. -/

@[expose] public section

namespace PHCC.Influence
open Finset

/-- For a set of one or two bits, odd intersection means exactly one hit. -/
theorem odd_count {n s : ℕ} (hs : s = 1 ∨ s = 2) (S : Finset (Fin n)) :
    (((univ : Finset (Fin n)).powersetCard s).filter (fun T => (S ∩ T).card = 1)).card =
      S.card * (n - S.card).choose (s - 1) := by
  have h : #((S.powersetCard 1) ×ˢ ((univ \ S).powersetCard (s-1))) =
      S.card * (n - S.card).choose (s - 1) := by
    rw [card_product, card_powersetCard, card_powersetCard,
      card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, Nat.choose_one_right]
  rw [← h]
  refine card_bij' (fun T _ => (S ∩ T, T \ S)) (fun P _ => P.1 ∪ P.2) ?_ ?_ ?_ ?_
  · intro T ht
    simp only [mem_filter,mem_powersetCard] at ht
    have he : T \ S = T \ (S ∩ T) := by
      ext i; simp only [mem_sdiff,mem_inter]; tauto
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,ht.2⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ T) (Subset.rfl),?_⟩⟩
    rw [he,card_sdiff_of_subset inter_subset_right,ht.2,ht.1.2]
  · rintro ⟨A,B⟩ h
    simp only [mem_product, mem_powersetCard] at h
    obtain ⟨⟨ha,ca⟩,⟨hb,cb⟩⟩ := h
    have hb' : ∀ i ∈ B, i ∉ S := fun _ hi => (mem_sdiff.mp (hb hi)).2
    have hd : Disjoint A B := disjoint_left.mpr fun _ hi hj => hb' _ hj (ha hi)
    have he : S ∩ (A ∪ B) = A := by
      ext i; simp only [mem_inter,mem_union]; grind
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_union_of_disjoint hd,ca,cb]; omega⟩,by rw [he,ca]⟩
  · intro T _
    ext i; simp only [mem_union,mem_sdiff,mem_inter]; tauto
  · rintro ⟨A,B⟩ h
    simp only [mem_product,mem_powersetCard] at h
    have ha := h.1.1
    have hb : ∀ i ∈ B, i ∉ S := fun _ hi => (mem_sdiff.mp (h.2.1 hi)).2
    apply Prod.ext <;> ext i <;> simp only [mem_inter,mem_union,mem_sdiff] <;> grind

end PHCC.Influence

/-!
# Walsh expansion and the sensitivity identities

An input X and a frequency S are both subsets of the n coordinates.
All expectations are exact rational averages on the Boolean cube.
-/

namespace PHCC.Influence

open Finset

variable {n s : ℕ}

/-- The sign of the Boolean function at input X. -/
def profileSign (F : ℕ → Bool) (X : Finset (Fin n)) : ℚ :=
  if F X.card then -1 else 1

/-- The Walsh character indexed by S. -/
def character (S X : Finset (Fin n)) : ℚ :=
  ∏ i ∈ S, if i ∈ X then (-1:ℚ) else 1

/-- The normalized Walsh coefficient of the sign profile. -/
def walsh (F : ℕ → Bool) (S : Finset (Fin n)) : ℚ :=
  (∑ X, profileSign F X * character S X) / 2^n

theorem character_flip (S X T : Finset (Fin n)) :
    character S (flip X T) = character S X * character S T := by
  unfold character
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hx : i ∈ X <;> by_cases ht : i ∈ T <;> simp [flip, hx, ht]

/-- Summing the products over all frequencies factors coordinate by coordinate. -/
theorem character_orthogonal (X Y : Finset (Fin n)) :
    (∑ S, character S X * character S Y) = if X = Y then (2:ℚ)^n else 0 := by
  let f (i : Fin n) := (if i ∈ X then (-1:ℚ) else 1) * (if i ∈ Y then (-1:ℚ) else 1)
  have hprod : (∑ S, character S X * character S Y) = ∏ i, (1 + f i) := by
    rw [prod_one_add, powerset_univ]
    refine sum_congr rfl fun S _ => ?_
    simp only [f, prod_mul_distrib, character]
  rw [hprod]
  by_cases h : X = Y
  · subst Y
    have he (i : Fin n) : 1 + f i = 2 := by
      by_cases hi : i ∈ X <;> norm_num [f, hi]
    simp [he]
  · rw [ite_eq_right h]
    have hne : ¬ ∀ i, i ∈ X ↔ i ∈ Y := fun ht => h (Finset.ext ht)
    obtain ⟨i, hi⟩ := not_forall.mp hne
    apply prod_eq_zero (mem_univ i)
    by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp_all [f]

private theorem scaled_walsh (F : ℕ → Bool) (S : Finset (Fin n)) :
    (2:ℚ)^n * walsh F S = ∑ X, profileSign F X * character S X := by
  unfold walsh
  field_simp

/-- Fourier inversion, including n = 0. -/
theorem walsh_inversion (F : ℕ → Bool) (X : Finset (Fin n)) :
    (∑ S, walsh F S * character S X) = profileSign F X := by
  apply mul_left_cancel₀ (by positivity : (2:ℚ)^n ≠ 0)
  rw [mul_sum]
  calc
    _ = ∑ S, ∑ Y, profileSign F Y * (character S Y * character S X) := by
      refine sum_congr rfl fun S _ => ?_
      rw [← mul_assoc, scaled_walsh, sum_mul]
      simp only [mul_assoc]
    _ = _ := by
      rw [sum_comm, sum_eq_single X]
      · rw [← mul_sum, character_orthogonal, ite_eq_left rfl, mul_comm]
      · intro Y _ hy
        rw [← mul_sum, character_orthogonal, ite_eq_right hy, mul_zero]
      · intro h
        exact (h (mem_univ X)).elim

/-- The change probability for a fixed set of flipped coordinates is
the Fourier mass of the characters that change sign under this flip. -/
theorem changes_walsh (F : ℕ → Bool) (T : Finset (Fin n)) :
    (changes F T : ℚ) = (2:ℚ)^n *
      ∑ S, (1 - character S T) / 2 * (walsh F S)^2 := by
  have hterm (S : Finset (Fin n)) :
      (2:ℚ)^n * ((1 - character S T) / 2 * (walsh F S)^2) =
        ∑ X, (walsh F S * character S X - walsh F S * character S (flip X T)) *
          profileSign F X / 2 := by
    calc
      _ = ((2:ℚ)^n * walsh F S) * ((1 - character S T) * walsh F S / 2) := by ring
      _ = _ := by
        rw [scaled_walsh, sum_mul]
        refine sum_congr rfl fun X _ => ?_
        rw [character_flip]
        ring
  calc
    _ = ∑ X, (profileSign F X - profileSign F (flip X T)) * profileSign F X / 2 := by
      rw [changes, powerset_univ, ← sum_boole]
      refine sum_congr rfl fun X _ => ?_
      cases hx : F X.card <;> cases hy : F (flip X T).card <;>
        norm_num [profileSign, hx, hy]
    _ = _ := by
      rw [mul_sum]
      simp_rw [hterm]
      rw [sum_comm]
      refine sum_congr rfl fun X _ => ?_
      rw [← sum_div, ← sum_mul, sum_sub_distrib, walsh_inversion, walsh_inversion]

private theorem sign_hit (S T : Finset (Fin n)) (hT : T.card ≤ 2) :
    (1 - character S T) / 2 = if (S ∩ T).card = 1 then (1:ℚ) else 0 := by
  have h : (S ∩ T).card ≤ 2 := (card_le_card inter_subset_right).trans hT
  unfold character
  rw [prod_ite_mem S T (fun _ => (-1:ℚ)), prod_const]
  have hc : (S ∩ T).card = 0 ∨ (S ∩ T).card = 1 ∨ (S ∩ T).card = 2 := by omega
  rcases hc with h | h | h <;> norm_num [h]

/-- Sum the change counts over all sets of one or two flipped bits.
The multiplicity of each frequency is the number of flip sets hitting
that frequency in exactly one coordinate. -/
theorem jointCount_walsh (F : ℕ → Bool) (hs : s = 1 ∨ s = 2) :
    (jointCount F n s : ℚ) = (2:ℚ)^n * ∑ S : Finset (Fin n),
      (S.card : ℚ) * ((n - S.card).choose (s-1) : ℚ) * (walsh F S)^2 := by
  rw [jointCount, Nat.cast_sum]
  simp_rw [changes_walsh]
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_mul, ← Nat.cast_mul, ← odd_count hs S, ← sum_boole]
  congr 1
  refine sum_congr rfl fun T hT => sign_hit S T ?_
  rw [(mem_powersetCard.mp hT).2]
  omega

private theorem sensitivity_walsh (F : ℕ → Bool) (hs : s = 1 ∨ s = 2) (hn : s ≤ n) :
    sensitivity F n s = (n:ℚ) / (n.choose s : ℚ) * ∑ S : Finset (Fin n),
      (S.card : ℚ) * ((n - S.card).choose (s-1) : ℚ) * (walsh F S)^2 := by
  rw [sensitivity, Nat.cast_mul, jointCount_walsh F hs]
  have hc : (n.choose s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  field_simp

/-- Average sensitivity is the first spectral moment of the sign profile. -/
theorem sensitivity_walsh_one (F : ℕ → Bool) (hn : 1 ≤ n) :
    sensitivity F n 1 = ∑ S : Finset (Fin n), (S.card : ℚ) * (walsh F S)^2 := by
  have hn' : (n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sensitivity_walsh F (Or.inl rfl) hn, Nat.choose_one_right, div_self hn']
  simp

/-- Flipping two distinct coordinates annihilates the parity frequency. -/
theorem sensitivity_walsh_two (F : ℕ → Bool) (hn : 2 ≤ n) :
    sensitivity F n 2 = ∑ S : Finset (Fin n),
      (2 * (S.card : ℚ) * ((n:ℚ) - S.card) / ((n:ℚ)-1)) * (walsh F S)^2 := by
  have hn' : (n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₁ : (n:ℚ) - 1 ≠ 0 := by
    have : (2:ℚ) ≤ n := by exact_mod_cast hn
    linarith
  rw [sensitivity_walsh F (Or.inr rfl) hn, Nat.cast_choose_two, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  have hS : S.card ≤ n := by simpa using card_le_univ S
  rw [show (2:ℕ)-1 = 1 by decide, Nat.choose_one_right, Nat.cast_sub hS]
  field_simp

end PHCC.Influence
