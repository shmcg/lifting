import PCProof.PCWord
import PCProof.PCMarkov
import PCProof.PCTensor
import PCProof.PCFour

/-!
# Entropy contraction for the uncertified erasure graph

The forward and reverse channels contract on every finite product. The
reference law through the intermediate word exactly recovers the edge law.
-/

namespace PCAll.Markov
open Channel
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

theorem forward_product (x : X V) : Contract (q x) (K x) := by
  have hc := tensor (fun i => Cell.forward (x i)) (fun i => Cell.between (x i))
    (fun i => Cell.contract_forward (x i))
  exact reindexInput code hc

theorem reverse_product (y : Y V) : Contract (t y) (fun x => K x y) :=
  tensor (fun i => Cell.reverse (code y i)) (fun i x => Cell.between x (code y i))
    (fun i => Cell.contract_reverse (code y i))

theorem contraction (B : Set (X V)) (r : ℕ) :
    Removal.Packing.Contracts Erase.left Erase.right (Erase.edge B r) := by
  exact Channel.contracts (fun x => x ∈ B) (fun y : Y V => ¬Cert B y.1 y.2 r)
    q t K m Erase.left_pos Erase.right_pos forward_product reverse_product
    (fun x => scaled_of_sub (forward_product x).subprob)
    (fun y => scaled_of_sub (reverse_product y).subprob)
    m_law m_pos (support B r) (ref B r)

end PCAll.Markov
