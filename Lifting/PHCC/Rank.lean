module

public import Lifting.Rank

@[expose] public section

/-! Rank inequalities for entrywise operations on communication matrices. -/

namespace PHCC

variable {X Y K ι : Type} [Fintype X] [Fintype Y] [Fintype ι] [Field K]

omit [Fintype Y] in
/-- Expand each column in a basis of the column space. -/
theorem rk_decompose (A : Matrix X Y K) :
    ∃ (u : Fin A.rank → X → K) (v : Fin A.rank → Y → K),
      ∀ x y, A x y = ∑ i, u i x * v i y :=
  Lifting.rank_decomposition A

omit [Fintype X] in
theorem rk_bound (A : Matrix X Y K) (u : ι → X → K) (v : ι → Y → K)
    (h : ∀ x y, A x y = ∑ i, u i x * v i y) :
    A.rank ≤ Fintype.card ι := by
  let B : Matrix X ι K := Matrix.of fun x i => u i x
  let C : Matrix ι Y K := Matrix.of v
  have hA : A = B * C := by ext x y; exact h x y
  rw [hA]
  exact (Matrix.rank_mul_le_left B C).trans B.rank_le_card_width

theorem rk_add (A B : Matrix X Y K) : (A + B).rank ≤ A.rank + B.rank := by
  obtain ⟨u, v, ha⟩ := rk_decompose A
  obtain ⟨s, t, hb⟩ := rk_decompose B
  have h := rk_bound (A+B) (Sum.elim u s) (Sum.elim v t) (by
    intro x y
    simp only [Matrix.add_apply, ha, hb, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr])
  simpa only [Fintype.card_sum, Fintype.card_fin] using h

omit [Fintype X] in
theorem rk_smul (c : K) (A : Matrix X Y K) : (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)).le

theorem rk_sub (A B : Matrix X Y K) : (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg]
  have hB : (-B).rank ≤ B.rank := by simpa using rk_smul (-1 : K) B
  exact (rk_add A (-B)).trans (Nat.add_le_add_left hB _)

theorem rk_pointwise_mul (A B : Matrix X Y K) :
    Matrix.rank (Matrix.of fun x y => A x y * B x y) ≤ A.rank * B.rank := by
  obtain ⟨u, v, ha⟩ := rk_decompose A
  obtain ⟨s, t, hb⟩ := rk_decompose B
  have h := rk_bound (ι := Fin A.rank × Fin B.rank)
    (Matrix.of fun x y => A x y * B x y)
    (fun i x => u i.1 x * s i.2 x) (fun i y => v i.1 y * t i.2 y) (by
      intro x y
      simp only [Matrix.of_apply, ha, hb, Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring)
  simpa only [Fintype.card_prod, Fintype.card_fin] using h

omit [Fintype X] in
theorem rk_rect (u : X → K) (v : Y → K) :
    Matrix.rank (Matrix.of fun x y => u x * v y) ≤ 1 := by
  exact Matrix.rank_vecMulVec_le u v

omit [Fintype X] in
theorem rk_ones :
    Matrix.rank (Matrix.of fun (_ : X) (_ : Y) => (1 : K)) ≤ 1 := by
  simpa using rk_rect (fun (_ : X) => (1 : K)) (fun (_ : Y) => (1 : K))

theorem rk_not (A : Matrix X Y K) :
    Matrix.rank (Matrix.of fun x y => 1 - A x y) ≤ 1 + A.rank := by
  exact (rk_sub (Matrix.of fun _ _ => 1) A).trans (Nat.add_le_add_right rk_ones A.rank)

theorem rank_sum_smul (A : ι → Matrix X Y K) (c : ι → K) (R : ℕ)
    (h : ∀ i, (A i).rank ≤ R) :
    (∑ i, c i • A i).rank ≤ Fintype.card ι * R := by
  classical
  suffices hs : ∀ s : Finset ι, (∑ i ∈ s, c i • A i).rank ≤ s.card * R by
    simpa using hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    exact (rk_add _ _).trans (Nat.add_le_add ((rk_smul _ _).trans (h i)) ih)

theorem rk_sum (A : ι → Matrix X Y K) (t : ι → K) (r : ℕ)
    (h : ∀ i, (A i).rank ≤ r) :
    Matrix.rank (Matrix.of fun x y => ∑ i, t i * A i x y) ≤ Fintype.card ι * r := by
  have he : (Matrix.of fun x y => ∑ i, t i * A i x y) = ∑ i, t i • A i := by
    ext x y
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [he]
  exact rank_sum_smul A t r h

theorem rk_prod (A : ι → Matrix X Y K) (r : ℕ) (h : ∀ i, (A i).rank ≤ r) :
    Matrix.rank (Matrix.of fun x y => ∏ i, A i x y) ≤ r ^ Fintype.card ι := by
  classical
  suffices hs : ∀ s : Finset ι,
      Matrix.rank (Matrix.of fun x y => ∏ i ∈ s, A i x y) ≤ r ^ s.card by
    simpa using hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    exact rk_ones
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ, Nat.mul_comm _ r]
    exact (rk_pointwise_mul (A i) (Matrix.of fun x y => ∏ j ∈ s, A j x y)).trans
      (Nat.mul_le_mul (h i) ih)

theorem rk_pow (A : Matrix X Y K) (n : ℕ) :
    Matrix.rank (Matrix.of fun x y => (A x y)^n) ≤ A.rank ^ n := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    rk_prod (ι := Fin n) (fun _ => A) A.rank (fun _ => le_rfl)

end PHCC
