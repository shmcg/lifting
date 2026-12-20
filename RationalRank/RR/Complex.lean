import RR.Base
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Real support witnesses from complex support witnesses

Project each entry by the same real linear functional. We avoid finitely
many slopes to preserve support. The complex column space has twice its
dimension when regarded as a real vector space.
-/
namespace RR
open Module

/-- A real linear functional can avoid vanishing on the nonzero entries
of a finite collection of complex numbers. -/
private theorem projection {α : Type} [Finite α] (z : α → ℂ) :
    ∃ L : ℂ →ₗ[ℝ] ℝ, ∀ a, L (z a) ≠ 0 ↔ z a ≠ 0 := by
  obtain ⟨t, ht⟩ := (Set.finite_range fun a => -(z a).re / (z a).im).exists_notMem
  refine ⟨Complex.reLm + t • Complex.imLm, fun a => ?_⟩
  constructor
  · intro h he
    exact h (by rw [he, map_zero])
  · intro h he
    change (z a).re + t * (z a).im = 0 at he
    by_cases hi : (z a).im = 0
    · simp [hi] at he
      exact h (Complex.ext he hi)
    · exact ht ⟨a, ((eq_div_iff hi).mpr (eq_neg_of_add_eq_zero_right he)).symm⟩

/-- The image of the complex column space, viewed as a real space, contains
all columns of the projected matrix. -/
private theorem rank_project {X Y : Type} [Fintype X] (A : Matrix X Y ℂ)
    (L : ℂ →ₗ[ℝ] ℝ) : (A.map L).rank ≤ 2 * A.rank := by
  let V := Submodule.span ℂ (Set.range A.col)
  have : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  let p : (X → ℂ) →ₗ[ℝ] (X → ℝ) := LinearMap.pi fun i => L.comp (LinearMap.proj i)
  let g := p.comp (V.subtype.restrictScalars ℝ)
  have hle : Submodule.span ℝ (Set.range (A.map L).col) ≤ LinearMap.range g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩, rfl⟩
  rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col A]
  calc
    _ ≤ finrank ℝ (LinearMap.range g) := Submodule.finrank_mono hle
    _ ≤ finrank ℝ V := LinearMap.finrank_range_le g
    _ = 2 * finrank ℂ V := by
      rw [← finrank_mul_finrank ℝ ℂ V, finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]

/-- Two complex support matrices of rank at most R give a real witness
when twice R fits the rank budget. -/
theorem real_witness {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : Finset ι → Bool} {R K : ℕ} (M : Bool → Matrix (Finset ι) (Finset ι) ℂ)
    (spec : ∀ c X Y, M c X Y ≠ 0 ↔ f (X ∩ Y) = c)
    (bd : ∀ c, (M c).rank ≤ R) (hk : 2 * R ≤ 2^K) : Nonempty (Witness ℝ f K) := by
  obtain ⟨L, hL⟩ := projection (fun a : Bool × Finset ι × Finset ι => M a.1 a.2.1 a.2.2)
  refine ⟨⟨fun c => (M c).map L, ?_, ?_⟩⟩
  · exact fun c X Y => (hL (c, X, Y)).trans (spec c X Y)
  · exact fun c => (rank_project (M c) L).trans ((Nat.mul_le_mul_left _ (bd c)).trans hk)

end RR
