# Nullstellensatz degree to algebraic tiling rank on four bits

Suppose a Boolean search relation $R$ has no partition of unity of degree below $d$ in the [multilinear basis](../../Index/Multilinear.lean) over a field $K$. For the [four-bit selector](../Gadget.lean), every [algebraic tiling](Lifting.lean#L28) of the lifted problem satisfies

$$
\sum_j \operatorname{rank}_K T_j \ge (\sqrt{\ell})^d,
\qquad \ell>1,\quad \ell^6=\ell+1.
$$

Each tile is a matrix supported where its label is valid, and the matrices sum to the all-ones matrix. Tiles may overlap and labels may repeat. The result includes characteristic two and covers promise relations by allowing every answer outside the promise.

The [selector base](Algebra.lean#L40) $\sqrt{\ell}\approx 1.065234$ is [strictly larger](../../Cycle/Corollaries.lean#L65) than the general cycle base $1.026118\ldots$. Since $\ell^{12}=(\ell+1)^2>4\ell$, we have [$(\sqrt{\ell})^{11}>2$](Lifting.lean#L43). For total search relations, the [deterministic communication bound](Lifting.lean#L55) is therefore $D\ge d/11$.

## Proof

1. The [selector instance](AlgebraRecovery.lean#L18) of the [shared scheme](../../Cycle/Scheme.lean) uses a [four-term identity](Algebra.lean#L124). Every term other than term zero [gains a factor of at least $\ell$](Algebra.lean#L135) in the product of the marginal weights. Only terms 2 and 3 contain $z-1$, so the number of coordinates with nonzero term index bounds the monomial width.
2. [Projection](../../Cycle/Projection.lean#L61) and [expansion](../../Cycle/Expansion.lean#L149) give one product weight normalized on every fiber. The [matrix expansion](../../Cycle/Rank.lean#L101) retains the coefficients. For nonnegative prices $w_j$, each nonzero [shifted monomial](AlgebraRank.lean#L25) of width $k$ in the recovered profile of $M_j$ satisfies $w_j^2\ell^k\le(\sum_i w_i\operatorname{rank}_K M_i)^2$.
3. [Reindexing the selector](Lifting.lean#L15) puts the identity on the same table as the analytic recovery proofs. With unit prices, the [common rank argument](../../Cycle/Lifting.lean#L38) groups tiles by answer and uses the [equivalence of the two degree conventions](../../Cycle/Degree.lean#L133).

Run `lake build --wfail --iofail Lifting.FourBit.Algebra.Lifting` from the repository root. The main declarations are in `FourBit.Algebra`.
