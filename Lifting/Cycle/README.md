# Algebraic recovery from cycles of column pairs

The [paper](https://shmcg.github.io/papers/nullstellensatz-lifting.pdf) gives the selector and cycle arguments. Import `Lifting.Cycle` and open `AlgebraicCycle`. The cycle proof and the [four-bit selector proof](../FourBit/Algebra/README.md) use the same projection, expansion and rank theorems. Each supplies its own local identity and marginal weights.

## Main statements

The input is a finite Boolean gadget `g : X → Y → Bool`. The proof field `K`
is arbitrary, including characteristic two. Write Γ = √ℓ for the unique
ℓ > 1 satisfying ℓ¹⁵ = ℓ³ + 1. Lean proves uniqueness in `ell_unique`
and the inequality Γ²⁷ > 2 in `gamma_pow`.

| Declaration | Conclusion |
| --- | --- |
| `cycle_recovery` | If the graph for g or its transpose contains a cycle, any finite family of matrices with nonnegative prices admits one normalized product weight satisfying all the degree bounds. |
| `cycle_rank_sum` | For each tiling of a lifted search problem of Nullstellensatz degree at least d, the sum of the matrix ranks is at least Γᵈ. Labels may repeat. |
| `cycle_protocol_bound` | Every correct deterministic protocol of depth D satisfies Γᵈ ≤ 2ᴰ. |
| `cycle_lifting` | Packages weighted recovery, the tiling lower bound, and D ≥ d/27 for all total search relations. |
| `balanced_characterization` | For balanced g on nonempty alphabets, the ordinary real rank of the table 2g−1 is at least two iff weighted recovery with base Γ holds, iff some exponential tiling bound holds, iff some positive linear communication bound holds. |
| `balanced_cycle_iff` | For balanced g, the same rank condition is equivalent to the graph containing a cycle. |
| `rank_one_obstruction` | For rank one, a single family on 2^(2k) bits has degree at least 2^k over every field and a protocol of depth at most 4k+2. |

The graph uses sets of columns. An edge orders its two pairs independently.
`HasCycle` asks for a positive-length closed walk. `hasCycle_iff` converts
between this condition and a finite nonempty family of ordered pairs with a
successor permutation and local row witnesses. In the tensor proof, a shared
pair has one fixed ordering. Each incident edge can use either orientation.

## Reading the degree statement

`profile g a c M z` is the sum of a(x)c(y)M(x,y) over the fiber of z.
`Recovered` requires the profile of the all-ones matrix to be identically
one. The corresponding matrix of weights has rank exactly one by
`normalized_rank_one`. For every index j and threshold d, the failure of
the j-th profile to have degree strictly below d implies

$$
w_j \Gamma^d \le \sum_i w_i \mathrm{rank}_K(M_i).
$$

For a nonzero profile take d to be its degree. The zero profile satisfies
every strict threshold, including d = 0. The theorem `hard_iff` identifies
the shifted monomial convention of `FourBit.Algebra.hard` with the absence
of a lower-degree partition of unity in ordinary multilinear coefficients.
The theorem `priced` permits different thresholds for different answers.

The universal properties quantify over small finite index types, which
include every `Fin n`. The direct instance theorems allow arbitrary universe
levels for the finite indices. All statements about protocols use CSLib's
deterministic binary protocol with an answer at each leaf.

## Proof map

* [Basic.lean](Basic.lean), [Graph.lean](Graph.lean), [Balanced.lean](Balanced.lean) and [Antichain.lean](Antichain.lean) construct
  the cycle witnesses. The balanced proof finds predecessors of alternating
  pairs directly. The antichain and biregular criteria are proved separately.
* [Scheme.lean](Scheme.lean) separates the local input spaces from the indices of the dual families.
  The [cycle instance](Six.lean#L91) uses three rows, two columns and five terms, with six samples
  per edge. [SixMass.lean](SixMass.lean) verifies the marginal weights and gain. The
  [selector instance](../FourBit/Algebra/AlgebraRecovery.lean#L18) uses four rows, four columns
  and four terms. Its weights give a [strictly larger base](Corollaries.lean#L65).
* [Projection.lean](Projection.lean#L61) multiplies the local gains across coordinates.
  [Selection](../FourBit/Algebra/Selection.lean#L70) accepts factors that depend on the row or
  column label, so each side can use its own input map directly.
* [Expansion.lean](Expansion.lean#L149) transfers the selected weights to the gadget and expands
  all rank-one products. [Rank.lean](Rank.lean#L101) combines their coefficients for rectangular
  matrices and bounds the resulting degrees. [Recovery.lean](Recovery.lean) applies these
  results to cycles in either orientation.
* [Degree.lean](Degree.lean#L61) groups repeated labels and relates shifted and ordinary monomials.
  [Lifting.lean](Lifting.lean), [Protocol.lean](Protocol.lean) and [Corollaries.lean](Corollaries.lean)
  connect polynomial partitions, matrix tilings and protocols.
* [Walsh.lean](Walsh.lean), [Ball.lean](Ball.lean), [Cheap.lean](Cheap.lean) and [Characterization.lean](Characterization.lean) prove
  the converse using signed Walsh messages and Hamming-ball interpolation.
* [Examples.lean](Examples.lean) checks the 3 × 4 path and a 6 × 7 cycle gadget that excludes
  the path in both orientations, even after output complementation.

## Check the proofs

Run these commands from the repository root after fetching the mathlib cache.

~~~sh
lake build Lifting.Cycle
lake env lean CheckCycle.lean
LEAN_NUM_THREADS=2 lake env leanchecker Lifting.Cycle
~~~

[CheckCycle.lean](../../CheckCycle.lean) prints the definitions, the main theorem statements and their axiom dependencies. The [root audit](../../Check.lean) also checks all imported local theorems.
