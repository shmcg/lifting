# Arthur–Merlin communication and Disjointness

In [`Has c a b f`](Basic.lean), Arthur samples a uniform public tape from a finite nonempty set. On each tape Merlin can name one of at most $2^c$ rectangles. A yes input belongs to the union with probability at least $a$ and a no input with probability at most $b$. Only the witness length $c$ is charged. Write $A_\delta(N)$ for the minimum cost of $\mathrm{DISJ}_N$ with $a=2/3$ and $b=\delta$, and $\mathrm{AM}(f)$ for cost at error $1/3$. All logarithms have base two.

| Result | Main Lean declaration | External inputs |
| --- | --- | --- |
| $n\le 10^{35}(c+1)^4 k^{10}$ with at most $k$ proofs per disjoint pair on each tape | [`disj_bounded_multiplicity`](Bounded/Uniform.lean) | None |
| $\Omega(n^{1/4})$ for Disjointness with at most one proof per disjoint pair on each tape | [`disj_unambiguous`](UAM/Uniform.lean) | None |
| A zero-test whose weight depends only on the family size | [`zero_test_coefficients`](ZeroCoefficients.lean) | None |
| Many sets of false witnesses, even on selected intersection sizes | [`disj_selected_patterns`](LayerDisj.lean) | None |
| Simultaneous bounds after pruning | [`disj_witness_patterns_under_pruning`](WitnessPruning.lean) | None |
| Limits of separate witness moments | [`separate_moment_obstruction`](ZeroObstruction.lean) | None |
| Polylogarithmic AM for Disjointness iff AM simulates every fixed level of the hierarchy at polynomial overhead | [`ph_subset_am_iff`](Collapse.lean) | None |
| Disjointness at soundness $2^{-t^\alpha}$ on $2^t$ bits | [`disj_power`](Precision.lean) | Walsh rigidity |
| Constant-error Tribes and its complement, and Disjointness at vanishing soundness | [`joint_lower_bound`](Tribes.lean) | Walsh rigidity and codes with good squares |

Import [`Lifting.AM`](../AM.lean). The namespace is `Cslib.Communication.Hierarchy.AM`.

## Bounded multiplicity

For $k\ge 1$, suppose that each disjoint input lies in at most $k$ rectangles per tape. The [weighted theorem](Bounded/Main.lean) gives $c+1=\Omega(n^{1/4}/k^{5/2})$ with guarantees $(2/3,1/3)$ or $(1,1/2)$. It allows arbitrary multiplicity on intersecting inputs, and uses soundness only when the intersection has size one. See the [proof guide](Bounded/README.md).

## Unambiguous AM

Suppose that on every public tape, each disjoint input belongs to at most one accepting rectangle. With error at most $1/3$, [`disj_unambiguous`](UAM/Uniform.lean) gives $c\ge n^{1/4}/2{,}000{,}000$ for $n\ge 4$. On an intersecting input all $2^c$ rectangles may overlap.

The [weighted version](UAM.lean) allows any finite distribution on tapes and uses soundness only for inputs with a single common coordinate. The [proof guide](UAM/README.md) explains the noisy split graph, search for a common label, and comparison of transcript distributions.

## The Möbius zero-test

The conceptual input is Sam McGuire’s zero-test for a prescribed family. Think of the coordinates as labels. A monomial on $B$ asks whether **all** the labels in $B$ are present. For a family $\mathcal F$ of $s$ nonempty sets, [`zero_test_coefficients`](ZeroCoefficients.lean) gives real coefficients with

$$
P(S)=\sum_{B\subseteq S} a_B,\qquad
P(\varnothing)=1,\qquad P(S)=0\quad(S\in\mathcal F),
$$

$$
\sum_B |a_B|\le 2^{8D(1+\lceil\log D\rceil)},
\qquad D=1+\lceil\log(s+1)\rceil.
$$

There is no restriction on $P$ elsewhere. This freedom is what removes the size of the label universe from the bound. The direct test $\prod_i(1-z_i)$ pays a factor of two for every coordinate.

**How the construction works.** Choose one representative from each nonempty set. On the $s+1$ rows $\mathcal F\cup\{\varnothing\}$ it suffices to test avoidance of the resulting set of at most $s$ coordinates. Write $Z_A(S)=\mathbf 1[A\cap S=\varnothing]$. The [main step](ZeroExpansion.lean) replaces an avoidance test on $v$ coordinates by tests on at most $kh$ coordinates, at a factor $(v+1)^h$ in weight, whenever there are fewer than $k^h$ rows.

To see the step, keep a set $G$ of coordinates the row must avoid. Among rows avoiding $G$, greedily pick a coordinate of $A$ that hits at least $k^{h-1}$ remaining rows, removing those rows each time. Fewer than $k$ picks suffice. Call the chosen coordinates $H$. In a fixed order on $A$, write $A_{<i}$ for the coordinates before $i$. Then

$$
Z_{G\cup A}=Z_{G\cup H}-\sum_{i\in A} z_i Z_{G\cup H\cup A_{<i}}.
$$

A row avoiding $G\cup H$ and meeting $A$ contributes to exactly one summand, at its first hit. In the $i$th summand we only need accuracy on rows containing $i$. Fewer than $k^{h-1}$ such rows avoid $G\cup H$. Recurse with $G\cup H$ as the new set to avoid. Along a branch at most $kh$ coordinates accumulate, and each level contributes at most $v+1$ terms. The [choice of scales](ZeroTest.lean) takes $L=\lceil\log D\rceil$, $k=2^{2^i}$ and $h=2^{L-i}$ for $i=L-1,\ldots,0$. At every stage $k^h>s+1$. Expanding the final small test directly gives the displayed bound.

## From zero-tests to witnesses

On tape $\rho$, let $L_\rho(x,y)$ be the set of all accepting labels. Use just the **distinct** sets of size at least two on intersecting inputs,

$$
\mathcal F_\rho=\{L_\rho(x,y):x\cap y\ne\varnothing,\ |L_\rho(x,y)|\ge2\}.
$$

Choose a separate zero-test $P_\rho$ for each tape. The [correction](WitnessCorrection.lean)

$$
Q_\rho(S)=1+(|S|-1)P_\rho(S)^2
$$

vanishes at the empty set and is at least one on every nonempty set. On an intersecting input it equals the acceptance indicator exactly. Singletons take care of themselves. This explains why the zero-test only has to handle ambiguous false witnesses.

A monomial becomes an intersection of rectangles, hence a rectangle regardless of degree. With $K=2^c$ and $w=\sum_B|a_B|$, [substitution](WitnessWeight.lean) therefore costs at most $1+(K+1)w^2$ in total absolute rectangle weight. On **at least one quarter of tapes**, every zero-test for $\mathcal F_\rho$ satisfies

$$
2^d\le 20\bigl(1+(K+1)w^2\bigr)
$$

whenever $300000(d+3)^2\le n$ ([`disj_witness_bound`](WitnessDisj.lean)). Otherwise keep a violating correction on each tape where one exists and put zero on the other tapes. The average $H$ is nonnegative everywhere, at least $2/3-1/4=5/12$ on disjoint pairs, and at most $1/3$ on intersecting pairs. The [signed test below](#the-signed-test-for-disjointness) gives a contradiction because its value on $H$ must be at least $1/20$.

For $c=o(\sqrt n)$, inserting the zero-test bound forces

$$
|\mathcal F_\rho|\ge 2^{\Omega(\sqrt n/\log n)}.
$$

The family also realizes $\Omega(\sqrt n/(c+1))$ different cardinalities. For this second conclusion, multiply one factor $1-|S|/a$ for each distinct cardinality $a$. [Both bounds](WitnessDisj.lean) hold on a common quarter of the tapes. Even if we allow arbitrary replacement rectangles within the same budget, the [same quarter can be chosen for every replacement](WitnessPruning.lean) preserving accepted yes inputs and introducing no new accepted no inputs. Choose a violating replacement on each tape where possible and apply the bound to the resulting protocol.

### The signed test for disjointness

[`disj_separator`](Spectral.lean) constructs a linear functional $\Psi$ with
$|\Psi(1_R)| \le 2^{-d}$ on every rectangle whenever $300000(d+3)^2 \le n$.
It guarantees $\Psi(H) \ge 1/20$ for every nonnegative matrix $H$ that is
at least $5/12$ on disjoint inputs and at most $1/3$ elsewhere. The
zero-test argument needs the freedom to let $H$ grow arbitrarily large
on disjoint inputs.

Lean gives a direct proof using [triples](SpectralDisj.lean). Each player
selects one element from each of $m=100000(d+3)^2$ disjoint triples.
Independently in each triple, choose a uniform pair of equal symbols with
probability $p$ and a uniform pair of distinct symbols otherwise. Write
$F_H(p)$ for the expected value of $H$. For $p<1$, conditional on disjointness, the
law is exactly the law at $p=0$. Thus [SpectralKernel](SpectralKernel.lean)
gives $F_H(p) \le (1-p)^m F_H(0)+1/3$.

[Centered finite differences](Nodes.lean) on a quadratic grid give
[nodes and weights](SpectralNodes.lean) with $100/m \le p_i \le 2/3$ and
$\sum_i |a_i| \le 11/10$. The functional

$$
\Psi(H) = F_H(0) - \sum_i a_i F_H(p_i)
$$

vanishes whenever $F_H$ is a polynomial of degree at most $d+2$.
The gap follows from $(1-p_i)^m \le 1/100$ and $\sum_{a_i>0} a_i \le 21/20$.

For rectangles, [SpectralRect](SpectralRect.lean) splits each indicator
into its mean and centered part one coordinate at a time. The transition
acts on these parts by $1$ and $\lambda(p)=(3p-1)/2$. Orthogonality reduces
the bound to testing the powers $\lambda^k$. [SpectralTest](SpectralTest.lean)
cancels the low powers exactly. For $k>d+2$, the bound
$|\lambda|\le 1/2$ at zero and every node gives $(1+11/10)2^{-k} \le 2^{-d}$.

### Which intersection sizes need zero-tests?

The same argument can concentrate the negative mass on overlap $1$
and the layers $400j^2$ for positive integers $j$. Replace evaluations
of $F_H$ at fixed probabilities by its [Bernstein coefficients](LayerBasic.lean).
The coefficient at index $a$ averages $H$ over inputs with exactly $a$
matches. Indeed, the [mixed moments](LayerProb.lean) are the probabilities
of sampling without replacement from $a$ matches and $m-a$ mismatches.

For $a\le m/2$, [LayerEigen](LayerEigen.lean) bounds the coefficient of
$\lambda^k$ by $(3/4)^k$ in absolute value. Write
$\lambda=p-(1-p)/2$ and take absolute values termwise. The mixed moments
are nonnegative, and the moment of $p^i$ is
$\binom ai/\binom mi\le 2^{-i}$. This gives the bound by expanding
$((1+p)/2)^k$.

[LayerNodes](LayerNodes.lean) interpolates at $1$ on the grid $100i^2$.
The signs alternate away from zero, so only $1$ and the even-index
grid points can receive negative weight. [LayerTest](LayerTest.lean)
cancels low degrees in the binomial basis and bounds the rest by spectral
decay. Only the negative terms require an upper bound on $H$.

In [`disj_selected_patterns`](LayerDisj.lean), take $D=3(d+2)$ and $m=200D^2$. For $n\ge3m$, both soundness and the family $\mathcal F_\rho$ can be restricted to

$$
|x\cap y|\in\{1\}\cup\{400j^2:1\le 2j\le D\}.
$$

The same $d$ works in the [weight bound](WitnessBound.lean#L52). This proof uses a ternary product distribution and coefficient extraction in place of the pattern matrix argument in the research note.

## Why separate moments do not suffice

For $1\le n\le d$ and $800nd^2\le K<2^n$, [`separate_moment_obstruction`](ZeroObstruction.lean) gives one distribution on subsets of $[K]$ for each input. Disjoint pairs have a singleton with probability one. Intersecting pairs have an even number of labels, with probability below $1/3$ of having any.

A single random family of $K$ rectangles reproduces **every marginal on at most $d$ labels** at every input. Even for larger $U$, each individual inclusion probability $\Pr[U\subseteq L(x,y)]$ is a nonnegative combination of rectangles of total weight at most one. Yet no distribution on rectangle families reproduces all the full laws.

The construction [changes count distributions](ZeroMoments.lean) while preserving their first $d$ binomial moments. [Uniform relabeling](ZeroLocal.lean) turns these into inclusion probabilities. [Inclusion–exclusion](ZeroMarginal.lean) recovers all small marginals. A joint realization would force the parity of the count to equal Disjointness everywhere on a single tape. This contradicts [rank over $\mathbb F_2$](ZeroParity.lean), since a sum of $K$ rectangles has rank at most $K$ and the Disjointness matrix has rank $2^n$.

## The communication bounds

### Disjointness at small soundness

For every $0<\alpha<2$, [`disj_power`](Precision.lean) proves, assuming [Walsh rigidity](../Hierarchy/Basic.lean),

$$
\limsup_{t\to\infty}\frac{A_{2^{-t^\alpha}}(2^t)}{t^{1+\alpha/2}}\ge1.
$$

In Lean, every leading constant $0<\eta<1$ works at arbitrarily large integer $t$. In particular $\delta=1/N$ gives exponent $3/2$. The integer theorem [`disj_sharp`](Precision.lean) works throughout $\log t\ll h(t)\ll t^2$, where both ratios of the smaller to the larger expression tend to zero and $\delta=2^{-h(t)}$.

1. Amplify a constant-error AM protocol and fix a tape with few errors. [Approximate its union of rectangles](../Hierarchy/Approximation.lean) over $\mathbb F_3$. [`masked_lower`](AmplifyRank.lean) applies the rank bound to masked inner product $I_m=x\cdot y\oplus a\oplus b$, giving cost $\Omega(\sqrt m)$. The [hierarchy guide](../Hierarchy/README.md) explains how the explicit geometric hypothesis implies the Walsh rigidity statement used here.
2. Let $p(m)$ be the minimum cost for $I_m$ at completeness $1/2$ and soundness $m^{-10}$. It lies between $\Omega(\sqrt m)$ and $m+1$. For $I_{rm}$, guess the $r$ block answers with odd parity. Check each proposed bit for a mismatch with $4r$ independent repetitions. [Pack all refutations](Trials.lean) for a fixed guess into a single Disjointness instance of width at most $4r^2 2^{p(m)}$.
3. The correct guess loses at most $4r^2m^{-10}$ in completeness before the outer call. Every wrong guess has a wrong bit. Even though Merlin sees all coins, a union bound over guesses gives soundness at most $2^r(2^{-4r}+2^{-h(t)})$. With $\ell=40\lceil\log m\rceil$, $t=p(m)+\ell$ and $r=h(t)-\ell$, [`disj_step`](Step.lean) gives $p(rm)\le r+A_{2^{-h(t)}}(2^t)$ for all sufficiently large $m$.
4. A uniform leading constant below one would contract $(p(m)+1)/\sqrt m$ by a fixed factor along $m\mapsto rm$. [Iteration](GrowthSharp.lean) contradicts the lower bound. [`power_window`](Growth.lean) handles rounding real powers.

A limitation of amplification is [`monotone_dnf_width`](Thinning.lean). A monotone DNF combining independent trials of biases $2/3$ and $1/3$ needs width at least $r$ to achieve completeness $2/3$ and soundness $2^{-r}$. Thinning the ones independently by half preserves any fixed satisfied term of width $w$ with probability at least $2^{-w}$.

### Tribes and its complement

Write $T_{R,N}$ for the predicate that every row of two $R\times N$ arrays has a common one. Put $N=2^t$, $R=2^{s(t)}$ where $s(t)\to\infty$ and eventually $s(t)\le t$. Assuming Walsh rigidity and [`GoodSquares`](Code.lean), [`joint_lower_bound`](Tribes.lean) proves, on one infinite sequence of sizes,

$$
\min\{\mathrm{AM}(T_{R,N}),\ \mathrm{AM}(\overline T_{R,N}),\ A_{1/R}(N)\}
=\Omega(t\sqrt{s(t)}).
$$

Here the minimum lets the cheapest of the three protocols change with the size. [`tribes_step`](Rows.lean) turns any such protocol into one for long inner product. With $p(m)$ now the constant-error cost, the [coded reduction](CodeReduction.lean) takes $t=\Theta(p(m)+1)$ and $r=\Theta(s(t))$. It costs at most $s(t)$ extra bits to guess a row. The [growth argument](GrowthCoded.lean) then applies to the minimum cost. Square Tribes and its complement both need $\Omega((\log N)^{3/2})$ infinitely often. [`disj_vanishing`](Tribes.lean) rules out uniform $O(\log N)$ cost for every soundness tending to zero.

The [promise version](Promise.lean) lets Bob use one word across all rows. Either some row is disjoint or every row has at least $s(t)$ common ones. In the single Disjointness problem soundness is only required at intersection sizes at least $s(t)$. The proof uses distinct column ranges for different rows and repeats coordinates.

### The coding input for Tribes

The geometric input remains an explicit hypothesis, `HasTowerEvaluations` in `CodeEvaluation.lean`. For each $d=8^i$ with $i\ge1$, take the algebra of functions regular away from one rational point $P$ over $\mathbb F_{64}$, evaluated at $6d$ other rational points. The second Garcia–Stichtenoth tower has genus $g\le d$ and more than $7d$ rational places ([Geil et al., p. 13](https://arxiv.org/pdf/1502.05507#page=13)). The hypothesis includes the increasing spaces $L(mP)$, the product inclusion $L(aP)L(bP)\subseteq L((a+b)P)$, the Riemann–Roch bound $\dim L(mP)\ge m+1-g$, and at most $m$ evaluation zeros for each nonzero member.

Lean proves the remaining steps. For $r\ge1$, choose the first such $d\ge r$. Evaluation on $L(2dP)$ is injective, so row reduction gives $r$ systematic coordinates. Products lie in the evaluation of $L(4dP)$, with relative distance at least $1/3$ and length $6d\le48r$ (`field64Squares_of_evaluation`).

`CodeField.lean` and `CodeSerialization.lean` use 36 bits per symbol. Pairwise sums of binary coordinates let an additive decoder recover field multiplication from bitwise products. Distinct systematic bits force distinct decoded words. This suffices for `GoodSquares 1728 108`, even if the decoder has a kernel.

In `code_reduction` the players encode columns of their $r\times m$ inputs. Each mismatch test is one masked inner product of length $m$. With probability at least $0.99$, at most $1/432$ of the positions have a faulty test for either bit. A row guesses a word of the target parity and erases up to that fraction. The true word can erase every fault. For the wrong parity, distance $1/108$ leaves a genuine mismatch outside both the faults and erasures, simultaneously for every row.

### The remaining constant-error question

Disjointness itself has a logarithmic $\Pi_1^{\mathrm{cc}}$ protocol. If its constant-error AM cost is polylogarithmic, the complement of an AM sample can be tested on the players’ rectangle membership lists. This gives [closure under complement](CollapseClosure.lean). Soundness amplification allows an existential block after the coins. Together these give [a polynomial-cost simulation at every fixed level](Collapse.lean), so $\mathrm{PH}^{\mathrm{cc}}\subseteq\mathrm{AM}^{\mathrm{cc}}$. The reverse implication for Disjointness already follows from the first level.

The witness results constrain how a cheap protocol could behave. For unrestricted AM, they leave open a superlogarithmic lower bound for **one constant-error Disjointness test**.
