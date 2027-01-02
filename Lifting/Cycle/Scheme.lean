module
public import Lifting.FourBit.Algebra.Selection

@[expose] public section
noncomputable section
namespace AlgebraicCycle
open Finset

/-- A local expansion with a distinguished term of index zero. Labels A and B
select maps from local input spaces U and V into the gadget. The two dual
families have index types I and H, which may differ from the input spaces.
The defaults give the original three-row, two-column cycle scheme. -/
structure Scheme {X Y : Type*} (g : X → Y → Bool) (K : Type*) [Field K] (l : ℝ)
    (S A B T : Type*) (U : Type := Fin 3) (V : Type := Bool) (I : Type := U) (H : Type := V)
    [Fintype S] [Fintype T] [Zero T] [DecidableEq T]
    [DecidableEq A] [DecidableEq B] [Fintype U] [Fintype V] [DecidableEq I] [DecidableEq H] where
  wt : S → ℝ
  pos : ∀ s, 0 < wt s
  left : S → A
  right : S → B
  row : A → U → X
  col : B → V → Y
  ri : S → T → I
  ci : S → T → H
  μ : A → I → ℝ
  ν : B → H → ℝ
  row_law : ∀ a i, (∑ s, if (left s, ri s 0) = (a,i) then wt s else 0) = μ a i
  col_law : ∀ b i, (∑ s, if (right s, ci s 0) = (b,i) then wt s else 0) = ν b i
  gain : ∀ s k, (if k = 0 then 1 else l) *
    (μ (left s) (ri s 0) * ν (right s) (ci s 0)) ≤
    μ (left s) (ri s k) * ν (right s) (ci s k)
  e : A → I → U → K
  ed : A → I → U → K
  h : B → H → V → K
  hd : B → H → V → K
  e_dual : ∀ a i j, (∑ x, ed a i x * e a j x) = if i = j then 1 else 0
  h_dual : ∀ b i j, (∑ y, hd b i y * h b j y) = if i = j then 1 else 0
  lm : S → U → K
  rm : S → V → K
  coef : S → T → Bool → K
  target : ∀ s z, coef s 0 z = 1
  identity : ∀ s u v z, (if g (row (left s) u) (col (right s) v) = z
    then lm s u * rm s v else 0) =
    ∑ k, coef s k z * (e (left s) (ri s k) u * h (right s) (ci s k) v)

end AlgebraicCycle
