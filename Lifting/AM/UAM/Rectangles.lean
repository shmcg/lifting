/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Problem

/-!
# Padding a family of rectangles

Each tape may have its own finite label type, including the empty type.
Inject the labels into the set of c-bit strings. Unused labels give
empty rectangles, so the pointwise acceptance event is unchanged.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace UAM

variable {n c : ℕ} {ι : Type} [Fintype ι]

def encode (h : Fintype.card ι ≤ 2^c) (i : ι) : Lab c :=
  Fin.castLE h (Fintype.equivFin ι i)

private theorem encode_injective (h : Fintype.card ι ≤ 2^c) :
    Function.Injective (encode h) := by
  intro i j e
  exact (Fintype.equivFin ι).injective (Fin.ext (congrArg (fun z : Lab c => z.val) e))

def padSide (A : ι → Set (W n)) (h : Fintype.card ι ≤ 2^c)
    (x : W n) (j : Lab c) : Bool :=
  decide (∃ i, encode h i = j ∧ x ∈ A i)

private theorem pad_iff (A B : ι → Set (W n)) (h : Fintype.card ι ≤ 2^c)
    (x y : W n) (j : Lab c) :
    (padSide A h x j = true ∧ padSide B h y j = true) ↔
      ∃ i, encode h i = j ∧ x ∈ A i ∧ y ∈ B i := by
  simp only [padSide, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i, hi, ha⟩, ⟨k, hk, hb⟩⟩
    have he := encode_injective h (hi.trans hk.symm)
    subst k
    exact ⟨i,hi,ha,hb⟩
  · rintro ⟨i, hi, ha, hb⟩
    exact ⟨⟨i,hi,ha⟩, ⟨i,hi,hb⟩⟩

def pad (A B : ι → Set (W n)) (h : Fintype.card ι ≤ 2^c)
    (u : ∀ x y, apart x y → ∀ i j, x ∈ A i → y ∈ B i → x ∈ A j → y ∈ B j → i = j) :
    Cover n c where
  A := padSide A h
  B := padSide B h
  uniq := by
    intro x y hd i j ha hb ha' hb'
    obtain ⟨i', rfl, hi, hi'⟩ := (pad_iff A B h x y i).mp ⟨ha,hb⟩
    obtain ⟨j', rfl, hj, hj'⟩ := (pad_iff A B h x y j).mp ⟨ha',hb'⟩
    exact congrArg (encode h) (u x y hd _ _ hi hi' hj hj')

theorem pad_hit (A B : ι → Set (W n)) (h : Fintype.card ι ≤ 2^c)
    (u : ∀ x y, apart x y → ∀ i j, x ∈ A i → y ∈ B i → x ∈ A j → y ∈ B j → i = j)
    (x y : W n) (w : ℝ) :
    w * hit (pad A B h u) x y = if ∃ i, x ∈ A i ∧ y ∈ B i then w else 0 := by
  have he : (∃ j, padSide A h x j = true ∧ padSide B h y j = true) ↔
      ∃ i, x ∈ A i ∧ y ∈ B i := by
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨i, _, hi⟩ := (pad_iff A B h x y j).mp hj
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, (pad_iff A B h x y _).mpr ⟨i,rfl,hi⟩⟩
  simp only [hit, pad, he, mul_ite, mul_one, mul_zero]

end UAM
