# Fixed-label collision hierarchies

For every integer $k\ge 2$, the same lifted family separates adjacent levels of communication complexity and structured Schur-state dimension. The proof uses the 15-bit masked inner product in [MaskedIP.lean](../Conical/MaskedIP.lean).

## Statements

Put $N=2^\ell$. There are $kN+1$ source indices. For each index the parties hold $\ell$ pairs of shares. Each pair $((u,s),(v,t))$ contributes the bit $\langle u,v\rangle\oplus s\oplus t$ with 14-bit payloads. The relation [Problem](Model.lean) asks for $k+1$ distinct indices having a common word. An output lists the indices in any order.

In [Cost](Model.lean), $p=(k-1)h+1$ pigeons each use a CSLib binary communication tree of depth at most $c$ to choose one of $h$ holes. The integer budget $b$ satisfies $p2^c\le 2^b$. Each injective listing of $k$ pigeons has one answer that works on every input where they collide. All listings of a given set have the same collision event, so one can fix a listing per set. The model gives no further communication to an answer decoder.

| Lean declaration in namespace `Collision` | Checked conclusion |
| --- | --- |
| [hierarchy](Hierarchy.lean) | Budget $k+17\ell$ succeeds at arity $k+1$. Every arity-$k$ budget satisfies $N\le C_k b^3$ for all sufficiently large $\ell$. |
| [strict](Hierarchy.lean) | Every family solvable at arity $k$ in cost polynomial in $\ell+1$ is solvable at arity $k+1$ with such cost. The explicit family separates them. |
| [triple_vs_pair](../Collision.lean) | The specialization to $k=2$ gives the fixed-label PPP lower bound. |
| [oneHoleStrong](OneHole.lean) | A single normalized linear functional bounds every compatible list of at most $2^a$ rectangles by $k-1+2^{-a-1}$ when $0<\ell\le a$ and $C_k a^3\le N$. |
| [dimension_hierarchy](DimensionHierarchy.lean) | Arity $k+1$ has dimension $N+(kN+1)N^{15}$. At arity $k$, $N\le C'_k\lceil\log_2 d\rceil^3$ for large $\ell$. |
| [dimension_lower](DimensionHierarchy.lean) | The same lower bound holds with invalid overlap at most $(8d((k-1)d+1))^{-2k}$. |
| [ordinary_psd](Ordinary.lean) | For the unordered witness count $V$, the real PSD rank of $V-\epsilon J$ is at most $Nk m^{k+1}+1$, where $m=(kN+1)N^{15}+1$, for every $\epsilon\le 1/(k+1)$. |
| [geometric_gap](../Collision.lean) | Bundles the last three comparisons for $\epsilon=2^{-N^2}$, independently of $d$. |

[HasStates](Dimension.lean) uses $p=(k-1)d+1$ trace-one states $P_i(x,y)=A_i(x)\circ B_i(y)$ with real PSD, entrywise nonnegative local factors. For each distinct tuple a permutation and a label are fixed before the input. The threshold applies to the trace of the product in that order. Allowing the permutation strengthens the lower bound relative to increasing order. The upper construction uses diagonal projectors and works in every order. [PSD](Factor.lean) uses ordinary trace factorizations. [WitnessCount.lean](WitnessCount.lean) counts each valid subset once. In particular no factorial is hidden in the shift.

## Proof guide

1. [Matching](Matching.lean) extends injection moments on Walsh characters to a linear functional. [Conical](Conical.lean) applies the existing [exact conical expansion](../Conical/Local.lean). A rectangle forcing a specified double collision has absolute weight at most $2^{-N}$.
2. [BadRows](BadRows.lean) recovers masked words in increasing or decreasing index order. For at least half the exposed indices the selected partner is earlier in one of these orders. This proof explicitly permits a different Bob input for each equality.
3. [Packing](Packing.lean) draws $t$ independent indices at each of the $k$ positions. Two selections in the resulting product grid share zero, one, or at least two positions. If a nonempty assigned label has probability at most $\alpha$ globally and at most $\beta$ after one entry is fixed, and each grid sees at most $Q$ labels, Cauchy–Schwarz bounds the squared surviving density by $Q(\alpha+k\beta/t+k^2/t^2)$. This replaces the draft's design of almost-disjoint sets.
4. [Popular](Popular.lean), [Records](Records.lean) and [Witness](Witness.lean) turn this estimate into a density bound for tuples having a common feasible column. [Sample](Sample.lean), [Shrink](Shrink.lean) and [Menu](Menu.lean) produce a deterministic partition that shrinks the private set and retains every feasible occurrence.
5. [Round](Round.lean), [Discard](Discard.lean) and [Iterate](Iterate.lean) charge each discarded occurrence on a refinement certifying a specified double collision. [Combine](Combine.lean) and [Parameters](Parameters.lean) account for all errors and the cubic budget. [Leaves](Leaves.lean) sums the one-hole bound over the transcripts of actual binary protocols.
6. The structured lower bound rounds diagonal products against the same functional. [DimensionUpper](DimensionUpper.lean) routes private shares into coordinate projectors. [Binomial](Binomial.lean) and [Occupancy](Occupancy.lean) build the independent ordinary PSD certificate.

The formalization treats this lifted family and the stated fixed-label models. It does not claim a separation of uniform TFNP classes, handle an interactive decoder after a collision, or formalize the draft's general protocol-to-state equivalence and shifted-factorization identity for arbitrary relations.

## Checks

From the project root with the pinned dependencies available, run

```sh
lake build Lifting.Collision
lake env lean CheckCollision.lean
LEAN_NUM_THREADS=1 lake env leanchecker Lifting.Collision
```

[CheckCollision.lean](../../CheckCollision.lean) reports the theorem statements and rejects axiom dependencies outside `propext`, `Classical.choice` and `Quot.sound` throughout the collision modules.
