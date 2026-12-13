# Separating $\Sigma_k^{\mathrm{cc}}$ from $\Pi_k^{\mathrm{cc}}$ at fixed polylogarithmic cost

Import `Lifting.Hierarchy` and open `Cslib.Communication.Hierarchy`. The main theorem is [`hierarchy_of_prices`](Separation.lean#L83). The same argument starts from an explicit matrix rigidity bound in [`hierarchy_of_rigidity`](Separation.lean#L70).

## Model and statement

A $\Sigma_k^{\mathrm{cc}}$ protocol has $k$ alternating quantifier blocks starting with $\exists$. A $\Pi_k^{\mathrm{cc}}$ protocol starts with $\forall$. Equivalently, these are depth-$k$ alternating formulas starting with OR and AND, respectively. A bottom OR takes rectangles as inputs. A bottom AND takes their complements.

We measure cost by the maximum number of bits in a quantifier block, equivalently the ceiling of the maximum log fan-in. Logs are base two. The [Lean definitions](Basic.lean) correspond to the following cost bounds.

| Communication bound | Lean proposition |
| --- | --- |
| $\Sigma_k^{\mathrm{cc}}(f)\le t$ | `S k t f` |
| $\Pi_k^{\mathrm{cc}}(f)\le t$ | `P k t f` |

The [complete $\Pi_k^{\mathrm{cc}}$ formula](Universal.lean) $U_{k,t}$ has fan-in $2^t$ and one input bit per player per leaf, so $N=2^{kt}$ bits per player. By local substitutions at the leaves, it computes every $f$ with $\Pi_k^{\mathrm{cc}}(f)\le t$.

Assume Walsh rigidity. Fix $k\ge 1$ and let $d=2k$. For any positive integers $a,b$ with $b/a<(d-1)^{d-1}/d^d$, there are arbitrarily large $t$ such that

$$
\Pi_k^{\mathrm{cc}}(U_{k,t})\le t,\qquad
b\,t^d \le a\bigl(\Sigma_k^{\mathrm{cc}}(U_{k,t})\bigr)^{d-1}.
$$

In particular, [at level two](Separation.lean#L91),

$$
\limsup_{t\to\infty}\frac{\Sigma_2^{\mathrm{cc}}(\mathrm{Tribes}_{2^t})}{t^{4/3}}
\ge \frac{3}{4^{4/3}}.
$$

Here $\mathrm{Tribes}_n$ asks whether two $n\times n$ arrays have a common one in every row. The Lean statement uses the equivalent integer comparison $256b<27a$, so it includes the leading constant without rounding real exponents.

## Which parts are checked here?

The geometric input is [`HasRectanglePrices`](Geometry.lean#L63). For each bit length $m\ge16$, this asks for four-site prices on square matrices of order $2^m$ over $\mathbb F_3$. The [six conditions](Geometry.lean#L41) specify the rank and support endpoints, subadditivity in placements, the universal upper bound, equality for the Walsh matrix, and subadditivity of the spectral value under matrix addition.

[Alman's Theorem 1.1](https://github.com/jalman/papers/blob/main/wht-razborov-rigid.pdf) follows from those properties in [`RectanglePrice.rank_gt`](Geometry.lean#L159). Changing at most a $2^{-32}$ fraction of entries leaves rank greater than $2^{\sqrt m}$. The hierarchy proof uses the weaker [integer form](Basic.lean) allowing any constant $C$ in $m\le C(r+1)^2$ when the approximant has rank at most $2^r$.

The proof of existence of the prices remains external to this package. See OpenAI, [*The logarithmic exponent of finite Fourier transforms*, §2](https://mathcommunity.github.io/oai-math-revised/papers/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf). The upstream Lean development uses [Lean 4.34.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lean-toolchain), while this package pins [Lean 4.37.0-rc2](../../lean-toolchain). Relevant upstream results include the [spectral plane](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean), [endpoint formulas](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/FiniteFourier/PhaseRegroup.lean), [character-table price](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/FiniteFourier/CharacterSaturation.lean) and [spectral subadditivity](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/FiniteFourier/PhaseValueLaws.lean). The local theorem takes the specialized price properties as an argument. It introduces no project axiom.

## The $\Sigma_k^{\mathrm{cc}}$ lower bound

1. **Approximate a formula.** [Linear tests](Hash.lean) over $\mathbb F_3$ detect nonzero inputs. At a gate with error budget $2^{-e}$, reserve half for the tests and divide the other half among the children. The root uses constantly many tests at constant error. [The resulting sign matrix](Approximation.lean#L216) has log-rank $O_k((t+1)^k)$.
2. **Start with the optimal protocol.** For masked inner product $I_m(x,a,y,b)=x\cdot y\oplus a\oplus b$, flipping a mask complements the answer. Thus $p(m)=\Sigma_k^{\mathrm{cc}}(I_m)=\Pi_k^{\mathrm{cc}}(I_m)$. Restricting both masks to zero and applying rigidity gives [a lower bound](Separation.lean#L33) $m\le C_k(p(m)+1)^{2k}$.
3. **Test many blocks.** Let $B_m$ be the [conjunction of $r=(p(m)+1)^2$ independent copies](Blocks.lean) of $I_m$ and put $D(m)=\Sigma_k^{\mathrm{cc}}(B_m)$. Merging the top AND gates gives $\Pi_k^{\mathrm{cc}}(B_m)\le p(m)+\lceil\log r\rceil$. Choosing $r$ as a function of $p(m)$ avoids needing a matching upper bound on $p$.
4. **Guess the block answers.** For $1\le s\le r$, guess an odd-parity word of $s$ answers. Each check is a local substitution into the conjunction, with unused blocks fixed to true. The guess merges with the outer OR. Thus [`ipCost_step`](Recurrence.lean#L88) gives $p(sm)\le s+D(m)$.
5. **Iterate.** If $D$ were too small at every large length, taking $s=\lfloor D(m)/(d-1)\rfloor$ would shrink $(p(m)+1)^d/m$ by a fixed factor at every step. This contradicts step 2. [Growth](Growth.lean) controls the integer rounding and [Sharp](Sharp.lean) absorbs the logarithmic overhead. Universality transfers the gap to $U_{k,t}$.

## Fixed budgets and the full hierarchy

The [block problem](Budgets.lean) uses only polynomially many input bits in the $\Pi_k^{\mathrm{cc}}$ budget. For each fixed integer $a\ge 1$, [nonuniform padding](Padding.lean) gives a family $f$ on $N=2^n$ bits per player with

$$
\Pi_k^{\mathrm{cc}}(f)\le n^a \quad\text{for all }n,\qquad
\Sigma_k^{\mathrm{cc}}(f)=\Omega_{k,a}\!\left(n^{2ka/(2k-1)}\right)
\quad\text{for infinitely many }n.
$$

Complementing $f$ interchanges $\Sigma_k^{\mathrm{cc}}$ and $\Pi_k^{\mathrm{cc}}$. The family may depend on $a$. To separate the full classes, one family must have a polylogarithmic $\Pi_k^{\mathrm{cc}}$ protocol and no polylogarithmic $\Sigma_k^{\mathrm{cc}}$ protocol.

The optimal target is logarithmic $\Pi_k^{\mathrm{cc}}$ cost versus linear $\Sigma_k^{\mathrm{cc}}$ cost. The [leaf-bit simulation](Simulation.lean) rules out constant versus linear. For $k\ge 2$, the [expansion bound](Expansion.lean#L84) gives $\Sigma_k^{\mathrm{cc}}(f)\le t2^t+2t+1$ whenever $\Pi_k^{\mathrm{cc}}(f)\le t$. For the balanced tree this upper bound is $O(N^{1/k}\log N)$, so a linear lower bound would require a different construction.

## Covers, moments and cancellation

The masked blocks have [uniform local symmetries](Symmetry.lean). A [greedy covering argument](Cover.lean) turns a single witness surviving on a $2^{-u}$ fraction of positives into a protocol. [`tribes_cover_gap`](CoveringBound.lean#L78) exhibits distributions on positive Tribes inputs where every sound witness with $2^u$ refuting rectangles has mass below $2^{-u}$ if $80u^3<t^4$. The distributions come from local maps of independent positive blocks and can include rows with several common ones. The bound leaves the uniform exact-one covering problem open.

The separate [moment criterion](Moments.lean) is unconditional. For a set $V$ to cover and a set $W$ to avoid, join two pairs in $V$ if either cross lies in $W$. A cover by $K$ rectangles exists exactly when this graph is $K$-colorable. Let $d\ge1$ with $2^d>K$. Over **any field**, the same condition is equivalent to having moments $\mu_S$ nonzero on singletons, vanishing on sets containing an edge, and satisfying

$$
\operatorname{rank}(\mu_{A\cup B})_{|A|\le d,\ |B|\le 2d}\le K.
$$

A [coloring](MomentCover.lean) supplies moments by counting color classes. Conversely, [a degree-$d$ row outside the span of shorter rows](MomentSpan.lean) would force $2^d$ independent rows. The resulting [multiplication operators](MomentOperators.lean) are commuting idempotents, whose [common eigenbasis](MomentColor.lean) gives a coloring. [`sigma_two_iff_moments`](Moments.lean#L80) characterizes $\Sigma_2^{\mathrm{cc}}$ protocols. [`block_moment_gap`](MomentGap.lean) transfers the block lower bound to these matrices over every field.

The [degeneration example](Degeneration.lean) illustrates why it matters to retain consistency. Its zero test contains the complement of inner product, although a deformation uses only $m+1$ products of linear forms away from zero. The limiting tensor has exact rank $2m+1$. [Interpolation](PowerRank.lean) bounds the rank of its $n$th tensor power by $(n+1)(m+1)^n$ over every field with at least $n+1$ distinct nonzero elements.

## Arthur–Merlin protocols

The [AM proof map](../AM/README.md) treats the same square Tribes function and its complement at constant error. It also explains how the [Möbius zero-test](../AM/README.md#the-möbius-zero-test) constrains false witnesses for Disjointness independently of the geometric input.
