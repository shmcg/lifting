# Conical lifting with constant-size gadgets

How many rectangles does it take to cover **one fiber** of blockwise inner product? Fix a target word $b$ and a predicate $P$ accepting $b$. A cover must include every input pair mapping to $b$, and every pair in every rectangle must map to a word satisfying $P$. If fixing fewer than $d$ bits of $b$ never forces $P$, then even an overlapping cover needs at least $2^d$ rectangles. Each player supplies just sixteen bits per block.

The [fiber theorem](IP16.lean#L29) and the [Max 3-XOR lower bound](Max3XOR.lean#L78) use the same decomposition of a nonnegative product into subcubes. They use different gadgets. All declarations below are in `Cslib.Communication.Conical`.

## The decomposition

Let $G:X\times Y\to\{0,1\}$ have finite nonempty input alphabets. Write $G^n$ for blockwise application. The input variables are independent and uniform. All norms use uniform probability. Assume [`Mixing G m`](Basic.lean#L43) for $m\ge 10$. Every row and column is balanced, and the signed averaging operator

$$
(Tp)(y)=\mathbb E_x\big[(2G(x,y)-1)p(x)\big]
$$

and its transpose both have $L_2$ operator norm at most $m^{-2}$. Put $L=m/5$. For any nonnegative $u$ on $X^n$ and $v$ on $Y^n$, [`Mixing.expansion`](Local.lean#L208) gives coefficients $c_\tau\ge 0$ with

$$
\mathbb E[u(x)v(y)\mid G^n(x,y)=z]
=\sum_\tau c_\tau\,\mathbf 1[z\text{ extends }\tau],
\qquad
\sum_\tau L^{|\tau|}c_\tau\le \|u\|_2\|v\|_2.
$$

Here $\tau$ is a partial assignment and $|\tau|$ counts its fixed coordinates. We call the conditional average on the left the *profile*. The same coefficients work for every $z$.

The key is to [split one coordinate](Local.lean#L177) simultaneously for all pairs of suffixes. Each term leaves the bit free or fixes it to zero or one. [Sign rounding](Rounding.lean#L111) handles small deviations from uniformity. [Sampling](Row.lean#L41) handles large deviations. Each side pays for **both** fixed values in a single [second-moment bound](Budget.lean). This lets the [induction](Tensor.lean#L141) apply Cauchy–Schwarz at each step without accumulating an extra factor per block.

## Certificates and partitions

For a sound rectangle, take $u,v$ to be its two indicator functions. Its profile vanishes outside $P$. By nonnegativity, every positive term that contains $b$ is a certificate for $P$ at $b$. Each such term has width at least $d$, so the rectangle covers at most an $L^{-d}$ fraction of the fiber.

[Masked inner product](MaskedIP.lean#L77) on fourteen bits with one mask bit per player gives $L=2$. Restrict the two ordinary sixteen-bit inputs to $(s,1,x)$ and $(1,t,y)$. Their inner product modulo two is $s\oplus t\oplus\langle x,y\rangle$. Pulling back a cover preserves its size. This gives [at least $d$ nondeterministic bits](Nondeterministic.lean#L32) when the answer is forced at $b$. For a partial Boolean function, allow either answer off the promise.

For example, [covering the zero fiber while avoiding words of weight $k$](IP16.lean#L52) takes at least $2^{n-k+1}$ rectangles for $1\le k\le n$. Fixing only $n-k$ zeros leaves room for all $k$ ones.

The same argument yields a [weighted overlap bound](Partition.lean#L80). The [rectangle-to-subcube](Partition.lean#L120) and [subcube-to-rectangle](PartitionUpper.lean#L84) maps for fractional partitions preserve labels and the error guarantee on the promise.

## Approximate nonnegative rank

Suppose every nonnegative combination of subcubes of width below $d$ has uniform error at least $\delta$ against $f$. If a sum of $r$ nonnegative rank-one matrices approximates $f\circ G^n$ entrywise to error $0\le\xi\le\delta$, [truncating the expansion](Rank.lean#L222) gives

$$
r(\|f\|_2+\xi)^2\ge L^{2d}(\delta-\xi)^2.
$$

Apply the decomposition to each rank-one term. By Cauchy–Schwarz and nonnegativity, the [total weighted cost](Rank.lean#L74) is at most $\sqrt{r}$ times the root mean square of the approximating matrix. The discarded terms must contribute at least $\delta-\xi$ at some word, and each costs at least $L^d$ per unit of coefficient.

## The Max 3-XOR threshold

A [common LP relaxation](XORRelaxation.lean#L36) shares its feasible set and assignment points across all instances on $N$ variables. Each instance has an affine objective that equals the fraction of equations satisfied at every assignment point and is bounded by the approximation factor times the optimum throughout the feasible set. Only inequalities count toward size.

For fixed $0<\varepsilon<1$, [`xor_gap`](Max3XOR.lean#L36) gives instances on $O_\varepsilon(d)$ variables with optimum at most $1/2+\varepsilon/8$. A normalized linear functional gives the score value one and is nonnegative on subcubes of width below $d$. [Replication](Replication.lean#L71) gives each variable 10,002 copies. Selecting one copy per variable and restricting to balanced tables realizes [balanced Index](BalancedIndex.lean#L133) with $L=2$.

At factor $2-\varepsilon$, every feasible objective value for these instances is at most $(2-\varepsilon)(1/2+\varepsilon/8)\le 1-\varepsilon/4$. For $d>3$, the [Sherali–Adams argument](SheraliAdams.lean#L174) applied to the slack $1-\varepsilon/4-\mathrm{score}$ forces $s+1\ge 4^d(\varepsilon/4)^2$ for $s$ inequalities. An affine Farkas certificate supplies one nonnegative factor per inequality and one more for constant slack. Padding gives [exponential size at factor $2-\varepsilon$](Max3XOR.lean#L78) for all sufficiently large $N$.

[At factor two](XOREndpoint.lean#L45), two nonnegative parity weights summing to one per triple suffice, using $2\binom{N}{3}$ inequalities. The objective is at most one, and one of the two constant assignments satisfies at least half the equations. The [assignment simplex](XORSimplex.lean#L33) gives exact optimization with $2^N$ inequalities.
