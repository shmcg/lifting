module
public import Lifting.Cycle.Basic
public import Lifting.FourBit.Algebra.AlgebraRecovery

@[expose] public section
noncomputable section
namespace AlgebraicCycle
open Finset

/-- A local expansion on three rows and two columns. Joint masses are
unnormalized. Label factors cancel from every mass comparison. -/
structure Scheme {X Y : Type*} (g : X → Y → Bool) (K : Type*) [Field K] (l : ℝ)
    (S A B T : Type*) [Fintype S] [Fintype T] [Zero T] [DecidableEq T]
    [DecidableEq A] [DecidableEq B] where
  wt : S → ℝ
  pos : ∀ s, 0 < wt s
  left : S → A
  right : S → B
  row : A → Fin 3 → X
  col : B → Bool → Y
  ri : S → T → Fin 3
  ci : S → T → Bool
  μ : A → Fin 3 → ℝ
  ν : B → Bool → ℝ
  row_law : ∀ a i, (∑ s, if (left s, ri s 0) = (a,i) then wt s else 0) = μ a i
  col_law : ∀ b i, (∑ s, if (right s, ci s 0) = (b,i) then wt s else 0) = ν b i
  gain : ∀ s k, (if k = 0 then 1 else l) *
    (μ (left s) (ri s 0) * ν (right s) (ci s 0)) ≤
    μ (left s) (ri s k) * ν (right s) (ci s k)
  e : A → Fin 3 → Fin 3 → K
  ed : A → Fin 3 → Fin 3 → K
  h : B → Bool → Bool → K
  hd : B → Bool → Bool → K
  e_dual : ∀ a i j, (∑ x, ed a i x * e a j x) = if i = j then 1 else 0
  h_dual : ∀ b i j, (∑ y, hd b i y * h b j y) = if i = j then 1 else 0
  lm : S → Fin 3 → K
  rm : S → Bool → K
  coef : S → T → Bool → K
  target : ∀ s z, coef s 0 z = 1
  identity : ∀ s u v z, (if g (row (left s) u) (col (right s) v) = z
    then lm s u * rm s v else 0) =
    ∑ k, coef s k z * (e (left s) (ri s k) u * h (right s) (ci s k) v)

end AlgebraicCycle
