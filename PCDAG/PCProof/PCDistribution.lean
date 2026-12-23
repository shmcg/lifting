import PCProof.PCCoupling
import PCProof.PCPullback
import PCProof.PCErase

/-! # One-sided sampling obligations independent of the DAG and field -/
namespace PCAll
open Finset
open scoped Classical

structure Sampler (I Q X : Type) [Fintype I] [Fintype Q] [Fintype X]
    [DecidableEq I] [DecidableEq Q] where
  side : Coupling.Side X I Q
  mask : X → Finset (I × Q)
  used : ∀ x i, side.active x i = true → (i,side.addr x i) ∈ mask x
  joint : ∀ P : Finset (I × Q), Finset P → Finset P → ℝ
  nn : ∀ P T S, 0 ≤ joint P T S
  law : ∀ (P : Finset (I × Q)) S, ∑ T, joint P T S = layerWeight (Fintype.card P) S.card
  charge : ∀ (P : Finset (I × Q)) (T U : Finset P) (r : ℕ), U.card ≤ r →
    (∑ S, joint P T S) ≤ (8:ℝ)^r * ∑ S ∈ univ.filter (fun S => T ∪ U ⊆ S), joint P T S
  marginal : ∀ (P : Finset (I × Q)) (T : Finset P),
    (∑ x with mask x = P ∧ readSet P (fun i => side.active x i = true) (side.addr x) = T,
      side.p x) = weight Erase.rate univ P * ∑ S, joint P T S

end PCAll
