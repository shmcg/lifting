import RR.Complex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# From rational rank and rational sparsity to support witnesses

The numerator of an exact Boolean quotient detects true inputs, and the
denominator minus the numerator detects false inputs. For a quotient of sparse
polynomials on the Boolean cube, each monomial on the intersection factors
as a product of one monomial in each party's input.
-/
namespace RR
open Finset

variable {𝕜 ι : Type} [Field 𝕜] [Fintype ι] [DecidableEq ι]
variable {f : Finset ι → Bool} {K : ℕ}

private theorem rank_diff {X : Type} [Fintype X] (Q P : Matrix X X 𝕜) :
    (Q - P).rank ≤ P.rank + Q.rank := by
  let U := Submodule.span 𝕜 (Set.range P.col)
  let V := Submodule.span 𝕜 (Set.range Q.col)
  have h : Submodule.span 𝕜 (Set.range (Q - P).col) ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hq : Q.col j ∈ V := Submodule.subset_span ⟨j, rfl⟩
    have hp : P.col j ∈ U := Submodule.subset_span ⟨j, rfl⟩
    exact (U ⊔ V).sub_mem (Submodule.mem_sup_right hq) (Submodule.mem_sup_left hp)
  simp only [← Matrix.finrank_span_range_col]
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank U V)

/-- Convert an entrywise quotient into the two complementary support matrices
over the same field. The denominator must be nonzero on every input. -/
theorem quotient_support (P Q : Matrix (Finset ι) (Finset ι) 𝕜)
    (hne : ∀ X Y, Q X Y ≠ 0)
    (he : ∀ X Y, P X Y / Q X Y = if f (X ∩ Y) then 1 else 0) :
    ∃ M : Bool → Matrix (Finset ι) (Finset ι) 𝕜,
      (∀ c X Y, M c X Y ≠ 0 ↔ f (X ∩ Y) = c) ∧ ∀ c, (M c).rank ≤ P.rank + Q.rank := by
  refine ⟨fun c => if c then P else Q - P, ?_, ?_⟩
  · intro c X Y
    have hp := (div_eq_iff (hne X Y)).mp (he X Y)
    cases hf : f (X ∩ Y) <;> cases c <;> simp [hf] at hp <;> simp [hp, hne]
  · intro c
    cases c
    · exact rank_diff Q P
    · exact Nat.le_add_right _ _

theorem rational_rank_witness (P Q : Matrix (Finset ι) (Finset ι) ℝ)
    (hne : ∀ X Y, Q X Y ≠ 0)
    (he : ∀ X Y, P X Y / Q X Y = if f (X ∩ Y) then 1 else 0)
    (hk : P.rank + Q.rank ≤ 2^K) : Nonempty (Witness ℝ f K) := by
  obtain ⟨M, h, hM⟩ := quotient_support P Q hne he
  exact ⟨⟨M, h, fun c => (hM c).trans hk⟩⟩

theorem complex_rational_rank_witness (P Q : Matrix (Finset ι) (Finset ι) ℂ)
    (hne : ∀ X Y, Q X Y ≠ 0)
    (he : ∀ X Y, P X Y / Q X Y = if f (X ∩ Y) then 1 else 0)
    (hk : 2 * (P.rank + Q.rank) ≤ 2^K) : Nonempty (Witness ℝ f K) := by
  obtain ⟨M, h, hM⟩ := quotient_support P Q hne he
  exact real_witness M h hM hk


/-- Value of a multilinear polynomial with monomials in S at the indicator of X. -/
def sparseValue (S : Finset (Finset ι)) (p : Finset ι → 𝕜) (X : Finset ι) : 𝕜 :=
  ∑ T ∈ S, if T ⊆ X then p T else 0

/-- One column suffices for each monomial in the factorization of the AND lift. -/
theorem sparse_rank (S : Finset (Finset ι)) (p : Finset ι → 𝕜) :
    (Matrix.of fun X Y => sparseValue S p (X ∩ Y)).rank ≤ #S := by
  let L : Matrix (Finset ι) S 𝕜 := Matrix.of fun X T => if ↑T ⊆ X then p T else 0
  let R : Matrix S (Finset ι) 𝕜 := Matrix.of fun T Y => if ↑T ⊆ Y then 1 else 0
  have he : (Matrix.of fun X Y => sparseValue S p (X ∩ Y)) = L * R := by
    ext X Y
    rw [Matrix.of_apply, sparseValue, ← sum_attach, Matrix.mul_apply, univ_eq_attach]
    apply sum_congr rfl
    intro T _
    by_cases hx : T.val ⊆ X <;> by_cases hy : T.val ⊆ Y <;>
      simp [L, R, subset_inter_iff, hx, hy]
  rw [he]
  exact (Matrix.rank_mul_le_left L R).trans (L.rank_le_card_width.trans_eq (Fintype.card_coe S))

theorem rational_sparse_witness (S T : Finset (Finset ι)) (p q : Finset ι → ℝ)
    (hne : ∀ X, sparseValue T q X ≠ 0)
    (he : ∀ X, sparseValue S p X / sparseValue T q X = if f X then 1 else 0)
    (hk : #S + #T ≤ 2^K) : Nonempty (Witness ℝ f K) := by
  apply rational_rank_witness (Matrix.of fun X Y => sparseValue S p (X ∩ Y))
    (Matrix.of fun X Y => sparseValue T q (X ∩ Y)) (fun X Y => hne _) (fun X Y => he _)
  exact (Nat.add_le_add (sparse_rank S p) (sparse_rank T q)).trans hk

theorem complex_rational_sparse_witness (S T : Finset (Finset ι)) (p q : Finset ι → ℂ)
    (hne : ∀ X, sparseValue T q X ≠ 0)
    (he : ∀ X, sparseValue S p X / sparseValue T q X = if f X then 1 else 0)
    (hk : 2 * (#S + #T) ≤ 2^K) : Nonempty (Witness ℝ f K) := by
  apply complex_rational_rank_witness (Matrix.of fun X Y => sparseValue S p (X ∩ Y))
    (Matrix.of fun X Y => sparseValue T q (X ∩ Y)) (fun X Y => hne _) (fun X Y => he _)
  exact (Nat.mul_le_mul_left 2
    (Nat.add_le_add (sparse_rank S p) (sparse_rank T q))).trans hk

end RR
