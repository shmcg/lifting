# Nullstellensatz degree to algebraic tiling rank on four bits

[The lifting theorem](Lifting.lean#L85) works for every field $K$, including characteristic two. Suppose a Boolean search relation $R$ has no partition of unity of degree below $d$ in the [multilinear basis](../../Index/Multilinear.lean). Any algebraic tiling of its lift by the [four-bit selector](../Gadget.lean) satisfies

$$
\sum_j \operatorname{rank}_K T_j \ge (\sqrt{\ell})^d,
\qquad \ell>1,\quad \ell^6=\ell+1.
$$

The [root exists](Algebra.lean#L40). Each tile is a matrix supported where its label is valid, and the matrices sum to the all-ones matrix. Tiles may overlap and labels may repeat. The result includes promise relations by allowing every answer outside the promise.

## Proof

1. The [local identity](Algebra.lean#L125) expands a weighted fiber indicator in four terms. The two terms involving the output carry a factor $z-1$. Each of these increases the product of the two marginal weights by at least $\ell$.
2. [Weighted elimination](Elimination.lean#L21) projects offered vectors away from pivots in order of decreasing price. [Tensorization](Selection.lean#L69) and [selection](AlgebraRecovery.lean#L66) yield row and column functionals that work for every rank-one term at once.
3. [Simultaneous recovery](AlgebraRank.lean#L39) constructs one rank-one weighting normalized on every fiber. For a list of matrices $M_j$ with prices $w_j\ge0$, any nonzero recovered term of width $k$ in entry $j$ satisfies $w_j^2\ell^k\le(\sum_i w_i\operatorname{rank}_K M_i)^2$.
4. [Taking unit prices](AlgebraRank.lean#L83) recovers a partition supported on the valid answers. [Expanding shifted monomials](Lifting.lean#L19) and [grouping equal labels](Lifting.lean#L47) give the same degree hypothesis as the Index lifting theorems.

## Verification

Run `lake build --wfail --iofail Lifting.FourBit.Algebra.Lifting` from the repository root. The main declarations are in the namespace `FourBit.Algebra`.
