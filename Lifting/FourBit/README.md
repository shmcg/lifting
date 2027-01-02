# Positive recovery on four bits

Alice holds two signs and Bob chooses a signed projection. Each fiber of the $n$-fold [selector](Gadget.lean#L24) has [exactly $8^n$ pairs](Fiber.lean#L34). Write $\Phi_n[u,v]\,(z)$ for the uniform mean of $u(x)v(y)$ over that fiber. All norms below use uniform probability measures.

[FourBit.Positive.positiveRecovery_strong](Recovery.lean#L77) gives a single family of nonnegative coefficients $c_\tau$ for every pair of nonnegative functions $u,v$. The index $\tau$ is a partial assignment, $|\tau|$ is its width, and $\tau\ni z$ means that $z$ extends $\tau$. Simultaneously for every word $z$,

$$
\Phi_n[u,v]\,(z)=\sum_{\tau\ni z} c_\tau,
\qquad
\sum_{\tau\ni z}\gamma^{|\tau|}c_\tau
\le \lVert u\rVert_p\lVert v\rVert_p
\le \lVert u\rVert_2\lVert v\rVert_2.
$$

The exponent stays at $p=199/100$. Lean checks the [exact weight](Scale.lean#L71), its [strict improvement](Scale.lean#L74) over the original four-bit weight, and the [comparison to the paper](Scale.lean#L47).

$$
\gamma=1+\frac{1}{432\cdot 2^{172800}}
>1+\frac{1}{16000\cdot 2^{180000}}
\ge 1+8^{-65536}.
$$

## Why the balanced argument works

Pair columns $0,3$ and $1,2$. Each pair consists of opposite columns. The table is symmetric, so we can also pair the rows. [Averaging the two orientations](Pair.lean#L51) gives four equally weighted terms. On each side, the [energy inequality](Pair.lean#L34) has contraction $3/4$. Its slack is $(3a-2)/4$ times the square of the parity coefficient.

The [balanced split](../Balanced/PositiveSplit.lean#L17) charges $1+6e+4e^2$ for squared bias. [Restoring the means](../Balanced/PositiveMixed.lean#L16) raises this to $a=1+6e+4e^2+\tfrac52(2-p)$. At $e=1/27$ we have $6(2-p)\le 1-3a/4$, as required by the [one-coordinate estimate](../Balanced/Positive.lean#L109). The [scale average](../Balanced/PositiveFloor.lean#L218) uses $864$ scales because $864e=32$.

The [local result](Recovery.lean#L22) holds for arbitrary finite nonempty suffix spaces. [Tensorization](../Balanced/Expansion.lean#L180) applies it to successive coordinates. Collecting repeated partial assignments gives the same coefficients at every word. Positive and SoS recovery use the same [identification of the balanced profile with the uniform fiber mean](Selector.lean#L45).

## Approximate nonnegative rank

Suppose $f$ has uniform distance at least $\delta$ from every nonnegative combination of subcubes of width below $d$. If $r$ nonnegative rank-one terms approximate the lift entrywise to error $0\le\xi\le\delta$, then [FourBit.Positive.conical_lifting_strong](Rank.lean#L100) gives

$$
r(\lVert f\rVert_2+\xi)^2\ge\gamma^{2d}(\delta-\xi)^2.
$$

[Matrix recovery](Rank.lean#L38) sums the individual expansions. Dropping terms of width at least $d$ loses at most $\gamma^{-d}$ times the pointwise price. The original [positiveRecovery](Recovery.lean#L88), [matrix_recovery](Rank.lean#L60) and [conical_lifting](Rank.lean#L126) statements remain available at the earlier weight.

From the repository root run `lake build --wfail --iofail Lifting.FourBit`. The [main audit](../../Check.lean#L114) checks both weights and both rank statements.
