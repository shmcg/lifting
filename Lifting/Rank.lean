module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Rank decomposition shared by signed, algebraic and probabilistic lifting. -/

@[expose] public section

/-- Expand every column in a basis of the column space. Only the row type must be finite. -/
theorem Lifting.rank_decomposition {X Y K : Type*} [Fintype X] [Field K] (M : Matrix X Y K) :
    ∃ (u : Fin M.rank → X → K) (v : Fin M.rank → Y → K),
      ∀ x y, M x y = ∑ i, u i x * v i y := by
  let V := Submodule.span K (Set.range M.col)
  let b := Module.finBasisOfFinrankEq K V M.finrank_span_range_col
  let c (y : Y) : V := ⟨M.col y, Submodule.subset_span (Set.mem_range_self y)⟩
  refine ⟨fun i => (b i).val, fun i y => b.repr (c y) i, ?_⟩
  intro x y
  let ev := (LinearMap.proj x : (X → K) →ₗ[K] K).comp V.subtype
  have he := congrArg (fun z : V => ev z) (b.sum_repr (c y))
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm] at he
  exact he.symm
