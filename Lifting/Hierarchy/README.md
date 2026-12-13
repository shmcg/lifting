# A separation at every fixed level from Walsh rigidity

Import `Lifting.Hierarchy` and open `Cslib.Communication.Hierarchy`. The main theorem is [`hierarchy_of_prices`](Separation.lean#L83). The same argument starts from an explicit matrix rigidity bound in [`hierarchy_of_rigidity`](Separation.lean#L70).

## Model and statement

[`S k t f`](Basic.lean) means that $f$ has a depth-$k$ alternating rectangle formula starting with OR, with every fan-in at most $2^t$. A bottom OR takes rectangles as inputs. A bottom AND takes their complements. The definition uses De Morgan duality, so the AND-rooted class `P k t f` is `S k t` for the complement. Cost is the least such $t$. Logs are base two.

The [complete tree](Universal.lean) $U_{k,t}$ starts with AND and has one input bit per player per leaf. There are $N=(2^t)^k$ bits on each side. A leaf can test any rectangle after local substitutions. This makes $U_{k,t}$ universal for the AND-rooted class of that depth and cost.

Let $d=2k$. For **every** fixed $k\ge 1$ and positive integers $b,a$ satisfying

$$
\frac{b}{a}<\frac{(d-1)^{d-1}}{d^d},
$$

there are arbitrarily large $t$ with $P_k(U_{k,t})\le t$ such that every OR-rooted formula of cost $u$ for this function satisfies $b t^d\le a u^{d-1}$. In particular, [at level two](Separation.lean#L91),

$$
\limsup_{t\to\infty}\frac{S_2(\mathrm{Tribes}_{2^t})}{t^{4/3}}
\ge \frac{3}{4^{4/3}}.
$$

Here $\mathrm{Tribes}_n$ asks whether two $n\times n$ arrays have a common one in every row. The Lean statement uses the equivalent integer comparison $256b<27a$, so it includes the leading constant without rounding real exponents.

## Which parts are checked here?

The geometric input is [`HasRectanglePrices`](Geometry.lean#L63). For each bit length $m\ge16$, this asks for four-site prices on square matrices of order $2^m$ over $\mathbb F_3$. The [six conditions](Geometry.lean#L41) specify the rank and support endpoints, subadditivity in placements, the universal upper bound, equality for the Walsh matrix, and subadditivity of the spectral value under matrix addition.

[Alman's Theorem 1.1](https://github.com/jalman/papers/blob/main/wht-razborov-rigid.pdf) follows from those properties in [`RectanglePrice.rank_gt`](Geometry.lean#L159). Changing at most a $2^{-32}$ fraction of entries leaves rank greater than $2^{\sqrt m}$. The hierarchy proof uses the weaker [integer form](Basic.lean) allowing any constant $C$ in $m\le C(r+1)^2$ when the approximant has rank at most $2^r$.

The proof of existence of the prices remains external to this package. See OpenAI, [*The logarithmic exponent of finite Fourier transforms*, §2](https://mathcommunity.github.io/oai-math-revised/papers/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf). The upstream Lean development uses [Lean 4.34.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lean-toolchain), while this package pins [Lean 4.37.0-rc2](../../lean-toolchain). Relevant upstream results include the [spectral plane](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean), [endpoint formulas](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/FiniteFourier/PhaseRegroup.lean), [character-table price](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/FiniteFourier/CharacterSaturation.lean) and [spectral subadditivity](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/FiniteFourier/PhaseValueLaws.lean). The local theorem takes the specialized price properties as an argument. It introduces no project axiom.

## Why reversing the top gate costs more

1. **Approximate a formula.** [Linear tests](Hash.lean) over $\mathbb F_3$ detect nonzero inputs. At a gate with error budget $2^{-e}$, reserve half for the tests and divide the other half among the children. The root uses constantly many tests at constant error. [The resulting sign matrix](Approximation.lean#L216) has log-rank $O_k((t+1)^k)$.
2. **Start with the optimal cost.** Let $p(m)$ be the minimum OR-rooted cost for $I_m(x,a,y,b)=x\cdot y\oplus a\oplus b$. Flipping a mask exchanges signs. Restricting the masks to zero and applying rigidity gives [a lower bound](Separation.lean#L33) $m\le C_k(p(m)+1)^{2k}$.
3. **Test many blocks.** For $r=(p(m)+1)^2$, let $D(m)$ be the OR-rooted cost of the [conjunction of $r$ independent copies](Blocks.lean) of $I_m$. Merging the top ANDs costs just $p(m)+\lceil\log r\rceil$ on the other side. Using this block count avoids needing a matching upper bound on $p$.
4. **Guess the block answers.** For $1\le s\le r$, guess an odd-parity word of $s$ answers. Each check is a local substitution into the conjunction, with unused blocks fixed to true. The guess merges with the outer OR. Thus [`ipCost_step`](Recurrence.lean#L88) gives $p(sm)\le s+D(m)$.
5. **Iterate.** If $D$ were too small at every large length, taking $s=\lfloor D(m)/(d-1)\rfloor$ would shrink $(p(m)+1)^d/m$ by a fixed factor at every step. This contradicts step 2. [Growth](Growth.lean) controls the integer rounding and [Sharp](Sharp.lean) absorbs the logarithmic overhead. Universality transfers the gap to $U_{k,t}$.

## Fixed budgets and the full hierarchy

[Before passing to the complete tree](Budgets.lean), the block problem uses only polynomially many bits in the easy budget. [Padding](Padding.lean) therefore gives, for each positive integer $a$, a family on $N=2^n$ bits per player with AND-rooted cost at most $n^a$ and OR-rooted cost $\Omega_{k,a}((n^a)^{2k/(2k-1)})$ infinitely often. The padding is nonuniform. Complementing reverses the two polarities.

This gives a different family for each budget. A full class separation needs **one** family with a polylogarithmic easy cost and no polylogarithmic hard cost. For unrestricted families the extremal target is logarithmic versus linear. The [leaf-bit simulation](Simulation.lean) rules out constant versus linear. For $k\ge2$, the [expansion bound](Expansion.lean#L84) is $t2^t+2t+1$. For the complete balanced tree this is $O(N^{1/k}\log N)$, so a linear lower bound would require a different construction.

## Covers, moments and cancellation

The masked blocks have [uniform local symmetries](Symmetry.lean). A [greedy covering argument](Cover.lean) turns a single witness surviving on a $2^{-u}$ fraction of positives into a protocol. [`tribes_cover_gap`](CoveringBound.lean#L78) exhibits distributions on positive Tribes inputs where every sound witness with $2^u$ refuting rectangles has mass below $2^{-u}$ if $80u^3<t^4$. The distributions come from local maps of independent positive blocks and can include rows with several common ones. The bound leaves the uniform exact-one covering problem open.

The separate [moment criterion](Moments.lean) is unconditional. For a set $V$ to cover and a set $W$ to avoid, join two pairs in $V$ if either cross lies in $W$. A cover by $K$ rectangles exists exactly when this graph is $K$-colorable. Let $d\ge1$ with $2^d>K$. Over **any field**, the same condition is equivalent to having moments $\mu_S$ nonzero on singletons, vanishing on sets containing an edge, and satisfying

$$
\operatorname{rank}(\mu_{A\cup B})_{|A|\le d,\ |B|\le 2d}\le K.
$$

A [coloring](MomentCover.lean) supplies moments by counting color classes. Conversely, [a degree-$d$ row outside the span of shorter rows](MomentSpan.lean) would force $2^d$ independent rows. The resulting [multiplication operators](MomentOperators.lean) are commuting idempotents, whose [common eigenbasis](MomentColor.lean) gives a coloring. [`sigma_two_iff_moments`](Moments.lean#L80) characterizes entire second-level protocols. [`block_moment_gap`](MomentGap.lean) transfers the block lower bound to these matrices over every field.

The [degeneration example](Degeneration.lean) illustrates why it matters to retain consistency. Its zero test contains the complement of inner product, although a deformation uses only $m+1$ products of linear forms away from zero. The limiting tensor has exact rank $2m+1$. [Interpolation](PowerRank.lean) bounds the rank of its $n$th tensor power by $(n+1)(m+1)^n$ over every field with at least $n+1$ distinct nonzero elements.
