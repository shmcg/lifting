# Positive recovery on four bits

In [the gadget](Positive.lean#L15), Alice holds two signs and Bob chooses one of the four signed projections. Each fiber of the $n$-fold product has [exactly $8^n$ pairs](Fiber.lean#L57). Write $\Phi_n[u,v](z)$ for the uniform mean of $u(x)v(y)$ on that fiber. All norms use uniform probability measures unless a weight is specified.

[FourBit.Positive.positiveRecovery](Recovery.lean#L101) proves that for every $n$ and all nonnegative $u,v$ there are nonnegative coefficients $c_\tau$ indexed by partial assignments such that, simultaneously for every $z$,

$$
\Phi_n[u,v](z)=\sum_{\tau\ni z} c_\tau,
\qquad
\sum_{\tau\ni z}\gamma^{|\tau|}c_\tau
\le \lVert u\rVert_p\lVert v\rVert_p
\le \lVert u\rVert_2\lVert v\rVert_2.
$$

Here $\tau\ni z$ means that $z$ extends $\tau$, and $|\tau|$ counts fixed bits. The [parameters](Scale.lean#L30) are $p=199/100$ and $\gamma=1+1/(16000\cdot 2^{180000})$. Lean [checks the comparison](Scale.lean#L38) $\gamma\ge 1+8^{-65536}$. The price bound charges only the terms meeting $z$.

## Proof

1. [Pair the columns](Factors.lean) into two addresses. Each address contributes a mean product times $1\pm st$, where $s$ and $t$ are signed biases normalized by the means. [Tilting](Norm.lean) by the $p$-th powers of the means accounts for their exact cost when they are restored. Zero means and null atoms require no positivity assumptions.
2. [Split](Terms.lean) each normalized kernel into two free products and two products for each literal. [Average](Average.lean) with the same weights for both outputs. The [tail inequality](Norm.lean#L122) permits the large inputs to be charged at power $p$.
3. The [scale argument](Floor.lean#L26) uses $R=2^{100}$, so $R^{2-p}=2$. At each magnitude $v\ge0$, the penalty $t^{2-p}v^p$ for $t<v$ is at most the increase of $\min(t^{2-p}v^p,2v^2)$ from $t$ to $Rt$. Summing over 900 scales costs at most $2v^2$ before averaging. The [one-sided bounds](Floor.lean#L228) include the charge for fixing a bit.
4. [Cauchy–Schwarz and restoration](Split.lean) give the bound for one address. [Hölder over the two addresses](Pair.lean#L235) closes [the local step](Recovery.lean#L57). [Tensorization](Positive.lean) and collecting equal partial assignments give the same coefficients at every word.

## Approximate nonnegative rank

[FourBit.Positive.conical_lifting](Rank.lean#L103) uses the existing conical degree definitions. Suppose $f$ has uniform distance at least $\delta$ from every nonnegative combination of subcubes of width below $d$. If $r$ nonnegative rank-one terms approximate the lift entrywise to error $0\le\xi\le\delta$, then

$$
r(\lVert f\rVert_2+\xi)^2\ge\gamma^{2d}(\delta-\xi)^2.
$$

[Matrix recovery](Rank.lean#L47) sums the individual expansions. Dropping terms of width at least $d$ loses at most $\gamma^{-d}$ times the pointwise price. This suffices because the approximation error is measured uniformly.

## Verification

From the repository root run `lake build --wfail --iofail Lifting.FourBit`. The [main audit](../../Check.lean#L52) checks the local step, the recovery theorem, the gain comparison and the rank transfer.
