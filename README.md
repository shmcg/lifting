# Lifting and the communication polynomial hierarchy

Lean 4 formalizations by Sam McGuire, built on [CSLib-frontier](https://github.com/cslib-community/cslib-frontier).

## A strict PPP hierarchy in communication complexity

For every fixed $k\ge 2$, [Collision.strict](Lifting/Collision/Hierarchy.lean#L31) proves a strict inclusion for fixed-label collision protocols of polylogarithmic cost.

$$
\mathsf{PPP}^{\mathrm{cc}}_k \subsetneq \mathsf{PPP}^{\mathrm{cc}}_{k+1}.
$$

The [separating problem](Lifting/Collision/Model.lean#L130) asks Alice and Bob to find $k+1$ distinct indices with the same image under a map from $kN+1$ indices to $N=2^\ell$ values. Each image bit is a masked inner product on 15 bits per party. In the [fixed-label model](Lifting/Collision/Model.lean#L30), each colliding tuple determines an answer in advance, with no further communication.

The [quantitative bounds](Lifting/Collision/Hierarchy.lean#L25) give an upper bound of $k+17\ell$ at arity $k+1$ and a lower bound of $\Omega_k(N^{1/3})$ at arity $k$. In particular, [finding three equal images](Lifting/Collision.lean#L42) costs $O(\log N)$ with triple collisions but requires $\Omega(N^{1/3})$ with pair collisions in ordinary fixed-label PPP.

[Proof guide](Lifting/Collision/README.md) · [Structured dimension and PSD rank](Lifting/Collision.lean#L26) · [Lean statements and axiom audit](CheckCollision.lean)

## Rational rank for AND-functions

Let $F(X,Y)=f(X\cap Y)$ for any Boolean function $f$ on subsets of a finite set. Let $R$ be the least integer such that the zeros and the ones of $F$ are each the support of a complex matrix of rank at most $R$.

[RR.rationalRankAND](RationalRank/RR.lean#L100) bounds the AND decision tree depth of $f$ by a polynomial in $\log_2(2R)$, independently of the number of variables. [RR.rankProtocol](RationalRank/RR.lean#L151) gives a deterministic protocol for $F$ with at most twice that depth bound. The [proof guide](RationalRank/README.md) gives the explicit bounds and the scope of the [paper](https://shmcg.github.io/papers/rational-rank-for-and-functions.pdf) covered by Lean.

Run `cd RationalRank && bash verify.sh` from the repository root to build this standalone Lean 4.37.0 package, check the [axioms](RationalRank/Audit.lean) and replay the proofs in Lean’s kernel.

## Constant-size lifting from polynomial calculus to rectangle DAGs

The [all-degree theorem](PCDAG/PCProof/RectangleLower.lean) fixes one Index alphabet $k$ for every field $K$, input length $n$ and Boolean search relation $R$. For $s=\mathsf{RectDAG}(R\circ\mathsf{Ind}_k^n)$ it proves

$
\mathsf{PC}_K(R)\le 256\lceil\log_2(2s)\rceil.
$

The [proof map](PCDAG/AllDegrees.md) gives the alphabet and the main lemmas. This bound applies to sublinear degree as well. The [exponent tradeoff](PCDAG/PCProof/PCTradeoff.lean) gives a fixed Index alphabet of size at most $2^{Ca}$ for each integer $a\ge 1$. With that alphabet, degree at least $d>0$ forces more than $2^{ad}$ vertices.

For every $\alpha>0$, the [linear-degree theorem](PCDAG/PCProof/Lifting.lean#L89) gives a fixed Index alphabet $q=q(\alpha)$ such that, for every sufficiently large $n$, every Boolean search relation $R$, and every field $K$,

$$
\mathsf{RectDAG}(R\circ\mathsf{Ind}_q^n)\le 2^n
\quad\Longrightarrow\quad
\mathsf{PC}_K(R)\le\lfloor\alpha n\rfloor.
$$

The [circuit theorem](PCDAG/PCProof/WalshLayout.lean#L82) gives an explicit monotone function on $L$ bits requiring $2^{\Omega(L)}$ internal fan-in-two gates at every sufficiently large length. The input selects binary vectors of weight at most 17 and the function tests whether they span a fixed target. The proof includes [expansion](PCDAG/PCProof/PotentialExpander.lean), [Tseitin degree over the rationals](PCDAG/PCProof/TseitinPC.lean), and the [circuit reduction](PCDAG/PCProof/Circuit.lean). The polynomial running time of Gaussian elimination is an informal observation.

[PCDAG](PCDAG/README.md) is a standalone Lean 4.29.0 package with its own mathlib pin. Run `cd PCDAG && bash check.sh` to build the proofs and check the [axiom audit](PCDAG/audit.txt). The root Lake build covers the separate CSLib-based library.

## Symmetric AND lifts in the communication polynomial hierarchy

Let $f_n(z)=F_n(|z|)$ be a symmetric Boolean family and write $M_f(x,y)=f_n(x\wedge y)$. Assuming the tensor price properties in characteristics two and three, the [AND-lift characterization](Lifting/PHCC.lean#L6554) and the [second-level theorem](Lifting/PHCC.lean#L7272) give

$$
M_f\in\mathrm{PH}^{\mathrm{cc}}
\quad\Longleftrightarrow\quad f\in\mathrm{AC}^0
\quad\Longleftrightarrow\quad M_f\in\Sigma_2^{\mathrm{cc}}\cap\Pi_2^{\mathrm{cc}}.
$$

Here [communication PH](Lifting/PHCC.lean#L3043) uses constant-depth, quasipolynomial-size circuits over arbitrary rectangle tests. The [ordinary circuits for $f$](Lifting/PHCC.lean#L4278) have polynomial size. Both models are nonuniform.

**Which profiles qualify?** [Exactly those](Lifting/PHCC.lean#L3051) for which $F_n$ is constant on $[u(n),n-u(n)]$ for some polylogarithmic $u$ and all sufficiently large $n$. For example, Disjointness only distinguishes weight zero. [Inner product mod two, majority of the intersection and the exact middle layer](Lifting/PHCC.lean#L3066-L3087) all change value in the middle, so the same assumptions put them outside communication PH.

**Where the assumptions enter.** Substituting $x_i\wedge y_i$ for each input of an ordinary circuit [gives the easy direction](Lifting/PHCC.lean#L4337) unconditionally. For the converse, [the argument over two fields](Lifting/PHCC.lean#L1822-L1843) gives periods that are powers of two and three on the remaining weights. Coprimality forces the profile to be constant there. Once the middle is constant, [explicit protocols for both outputs](Lifting/PHCC.lean#L7228) need no further assumption.

Lean takes `PHCC.Geometry 2` and `PHCC.Geometry 3` as [explicit hypotheses](Lifting/PHCC.lean#L1483-L1490). They supply [tensor prices](Lifting/PHCC.lean#L77-L88) for the matrices $\lambda^{|x\cap y|}$ with $\lambda\ne 0,1$. Lean checks [rigidity from those prices](Lifting/PHCC.lean#L99) and the subsequent deductions. The existence of the prices remains an external input.

**Quantitative lifting.** For each prime $p$, assuming `PHCC.Geometry p`, [the intersection lifting theorem](Lifting/PHCC.lean#L11299) gives a constant $C_p$ such that

$$
\mathrm{pdeg}^{p}_{1/3}(f_n)
\le C_p\log_2\!\left(1+\mathrm{prank}^{p}_{1/3}(M_f)\right).
$$

[Paper](https://shmcg.github.io/papers/simpler-phcc.pdf) · [Proof guide](https://github.com/shmcg/shmcg.github.io/tree/main/lean/simpler-phcc#readme) · [Lean statements and checks](CheckPHCC.lean)

## Separating $\Sigma_k^{\mathrm{cc}}$ from $\Pi_k^{\mathrm{cc}}$ at fixed polylogarithmic cost

For every fixed $k\ge 2$, the [hierarchy theorem](Lifting/Hierarchy/Separation.lean#L83) gives a family of functions with a logarithmic $\Pi_k^{\mathrm{cc}}$ protocol and a superlogarithmic $\Sigma_k^{\mathrm{cc}}$ lower bound at infinitely many input lengths. The proof assumes the Euclidean tensor geometry properties used in Josh Alman's Walsh–Hadamard rigidity argument.

Write $\Sigma_k^{\mathrm{cc}}(f)$ and $\Pi_k^{\mathrm{cc}}(f)$ for the minimum communication costs with $k$ alternating quantifier blocks, starting with $\exists$ and $\forall$, respectively. We measure cost by the maximum number of bits in a block.

The complete $\Pi_k^{\mathrm{cc}}$ formula $U_{k,t}$ has fan-in $2^t$ and $N=2^{kt}$ bits per player. For infinitely many $t$,

$$
\Pi_k^{\mathrm{cc}}(U_{k,t})\le t,\qquad
\Sigma_k^{\mathrm{cc}}(U_{k,t})=\Omega_k\!\left(t^{2k/(2k-1)}\right).
$$

| Level | $\Pi_k^{\mathrm{cc}}$ upper bound | $\Sigma_k^{\mathrm{cc}}$ lower bound infinitely often |
| --- | --- | --- |
| 2, [square Tribes](Lifting/Hierarchy/Separation.lean#L91) | $O(\log N)$ | $\Omega((\log N)^{4/3})$ |
| 3 | $O(\log N)$ | $\Omega((\log N)^{6/5})$ |
| 4 | $O(\log N)$ | $\Omega((\log N)^{8/7})$ |

[Padding](Lifting/Hierarchy/Budgets.lean#L69) gives a separation for **every fixed positive integer $a$**. There is a family $f$ with $\Pi_k^{\mathrm{cc}}(f)=O((\log N)^a)$ and $\Sigma_k^{\mathrm{cc}}(f)\notin O((\log N)^a)$. Complementing $f$ gives the reverse separation.

The family may depend on $a$. Proving $\Sigma_k^{\mathrm{cc}}\ne\Pi_k^{\mathrm{cc}}$ for the full classes requires **one family** with a polylogarithmic $\Pi_k^{\mathrm{cc}}$ upper bound whose $\Sigma_k^{\mathrm{cc}}$ cost exceeds every polylogarithmic bound. This remains open for $k\ge 2$.

**What would be optimal?** The strongest target is $\Pi_k^{\mathrm{cc}}(f)=O(\log N)$ and $\Sigma_k^{\mathrm{cc}}(f)=\Omega(N)$. Sending one input always costs $N$ bits. Conversely, [constant $\Pi_k^{\mathrm{cc}}$ cost implies constant $\Sigma_k^{\mathrm{cc}}$ cost](Lifting/Hierarchy/Simulation.lean#L25) at fixed depth. For $k\ge 2$, [expanding the first two layers](Lifting/Hierarchy/Expansion.lean#L84) gives

$$
\Pi_k^{\mathrm{cc}}(f)\le t \quad\Longrightarrow\quad
\Sigma_k^{\mathrm{cc}}(f)\le t2^t+2t+1.
$$

Thus a linear $\Sigma_k^{\mathrm{cc}}$ lower bound requires $t\ge\log N-\log\log N-O(1)$. For the balanced tree, $t=(\log N)/k$, so $\Sigma_k^{\mathrm{cc}}(U_{k,t})=O(N^{1/k}\log N)$. A superpolylogarithmic lower bound for that tree would already separate the full classes.

**What Lean checks.** The [geometric input](Lifting/Hierarchy/Geometry.lean#L41) is an explicit hypothesis. Lean proves [Alman's rigidity bound](Lifting/Hierarchy/Geometry.lean#L159) from it, then the transfer to all fixed levels. The [transfer](Lifting/Hierarchy/Separation.lean#L70) can also be used directly with a Walsh rigidity theorem. The [proof guide](Lifting/Hierarchy/README.md) gives the exact assumptions, upstream sources, covering bound and moment-matrix characterization.

## Arthur–Merlin communication

A cost-$c$ AM protocol samples a union of at most $2^c$ rectangles. Merlin sees the public randomness and names an accepting rectangle. The [AM proof map](Lifting/AM/README.md) separates the unconditional results about witnesses from the communication bounds that use external inputs.

**Bounded multiplicity.** Suppose each disjoint pair has at most $k\ge 1$ accepting labels on each public tape. With error $1/3$, [the unconditional lower bound](Lifting/AM/Bounded/Main.lean) is

$$
n\le 10^{35}(c+1)^4 k^{10}.
$$

In particular, [unambiguous AM](Lifting/AM/UAM/Uniform.lean) requires $\Omega(n^{1/4})$ bits. The number of accepting labels on intersecting inputs is unrestricted, and soundness is needed only at intersection size one. The [proof guide](Lifting/AM/Bounded/README.md) explains how the search halves the number of labels it considers together.

**What would a cheap protocol for Disjointness look like?** Fix a public tape and record the set of accepting labels at each intersecting input with at least two such labels. At cost $c=o(\sqrt n)$ and error $1/3$, on at least a quarter of tapes there must be

$$
2^{\Omega(\sqrt n/\log n)}
$$

**distinct sets** of this kind. The [Möbius zero-test](Lifting/AM/README.md#the-möbius-zero-test) turns a small family of sets into a low-weight polynomial correcting false acceptances. This [witness bound](Lifting/AM/WitnessDisj.lean) is unconditional. It even [holds on selected intersection sizes](Lifting/AM/LayerDisj.lean).

**Communication bounds.** Let $A_\delta(N)$ be the AM cost of $N$-bit Disjointness with completeness $2/3$ and soundness $\delta$. Assuming Walsh rigidity, [for every $0<\alpha<2$](Lifting/AM/Precision.lean),

$$
\limsup_{t\to\infty}\frac{A_{2^{-t^\alpha}}(2^t)}{t^{1+\alpha/2}}\ge1.
$$

With the additional [coding input](Lifting/AM/CodeEvaluation.lean), [square Tribes and its complement](Lifting/AM/Tribes.lean) both require $\Omega((\log N)^{3/2})$ AM communication at error $1/3$ on the same infinitely many side lengths $N$. Even arbitrarily slowly vanishing soundness rules out uniform $O(\log N)$ cost for Disjointness.

For unrestricted AM, a superlogarithmic lower bound for a single **constant-error** Disjointness test remains open here. [Polylogarithmic AM cost for Disjointness would imply](Lifting/AM/Collapse.lean) $\mathrm{PH}^{\mathrm{cc}}\subseteq\mathrm{AM}^{\mathrm{cc}}$.

## Constant-size lifting

The first three theorems below use fixed gadgets for all input lengths. The sum-of-squares theorem uses a fixed gadget when the degree lower bound is linear in the input length.

| Lower bound for | Transfers to | Applications |
| --- | --- | --- |
| [Deterministic communication](#deterministic-communication-to-real-communication) | Real communication | End of Line, End of Potential Line, clause search and proof depth |
| [Nullstellensatz degree](#nullstellensatz-degree) | Real communication and algebraic tiling rank | Monotone formulas, circuits and span programs |
| [Conical degree](#conical-degree) | Approximate nonnegative rank | Nondeterministic communication and Max 3-XOR LPs |
| [Sum of squares](#sum-of-squares) | Exact and approximate PSD rank | Max 3-XOR SDPs |

For a search relation $R$ on $m$ bits, $R\circ G^m$ asks Alice and Bob for a valid answer on the word $z_i=G(x_i,y_i)$. Every answer is allowed outside the promise. In the Index gadget $I_q$, Alice holds an address $a\in[q]$ and Bob a set $Y\subseteq[q]$. The output is $\mathbf 1[a\in Y]$. Balanced Index $B_q$ requires $|Y|=q/2$.

## Deterministic communication to real communication

**Every deterministic bit lower bound for balanced eight-entry Index transfers to real comparisons with sixteen entries.** The outer relation and its promise stay the same.

$$
D^{\mathrm{cc}}(R\circ B_8^m)\le 3\,253\,D_{\mathbb R}(R\circ B_{16}^m).
$$

Here $D^{\mathrm{cc}}$ counts bits and $D_{\mathbb R}$ counts adaptive comparisons $u(x)<v(y)$ of arbitrary private real values, both in the worst case. The [balanced simulation](Lifting/Index/Balanced16.lean#L228) has no additive loss. For [unrestricted tables](Lifting/Index/PromiseSimulation.lean#L141), the corresponding bound compares $I_{16}$ with $I_{256}$ at a factor of $22\,768$.

**Applications**

- **Clause search.** For every unsatisfiable CNF, the unrestricted simulation improves to [a factor of 775](Lifting/ProofComplexity/IndexLifting.lean#L54), independently of clause width. The [same bound](Lifting/Index/SubcubeSimulation.lean#L49) holds whenever each answer is valid on a subcube or nowhere.
- **Proof depth.** A family of $N$-variable CNFs of [width at most 27](Lifting/Pebbling/PTCProofDepth.lean#L45) has [linear-length Resolution refutations](Lifting/Pebbling/PTCProofDepth.lean#L54) but requires $\Omega(N/\log N)$ depth in [Stabbing Planes](Lifting/Pebbling/PTCProofDepth.lean#L114) and [binary semantic Cutting Planes](Lifting/Pebbling/PTCProofDepth.lean#L122).

### End of Line and End of Potential Line

A [critical block sensitivity bound](Lifting/Lines/Transfer.lean#L39) gives
$\mathrm{cbs}(R)\le 288\cdot3{,}253\,D_{\mathbb R}(R\circ B_{16}^m)$.
This detects hard search problems even when their algebraic degree is constant.

For the following explicit families, $N$ counts vertices and $m$ counts input bits.
Both use $O(N)$ bits. The degree bounds hold over every field.

| Search problem | Real communication after balanced Index | Algebraic degree |
| --- | --- | --- |
| [End of Line](Lifting/Lines/HostBounds.lean#L36), in-degree and out-degree at most three | [$\Omega(N/(1+\log N)^3)$](Lifting/Lines/HostBounds.lean#L88) | [Exactly one](Lifting/Lines/HostBounds.lean#L105) |
| [End of Potential Line](Lifting/Lines/GridDefs.lean#L51), two bits per pointer | [$\Theta(\sqrt N)$](Lifting/Lines/GridBounds.lean#L47) | [At most four](Lifting/Lines/GridDegree.lean#L216) |

The [EOL tiling](Lifting/Lines/HostBounds.lean#L115) has total rank at most $1+32m$.
The grid allows multiple paths. Its communication bound holds whether the answer names a sink or its predecessor. The degree bound uses the sink convention. The [proof guide](Lifting/Lines/README.md) describes the graph constructions and the reduction to unique disjointness.

## Nullstellensatz degree

**Over every field, Nullstellensatz degree lower-bounds real communication with sixteen-entry Index.** For a finite answer set, let $d_{\mathbb F}(R)$ be the least $d$ admitting one multilinear polynomial $p_j$ over $\mathbb F$ of degree at most $d$ per answer, such that for every Boolean input $z$,

$$
\sum_j p_j(z)=1,\qquad p_j(z)=0\quad\text{whenever }(z,j)\notin R.
$$

Then

$$
d_{\mathbb F}(R)\le 26\,024\,D_{\mathbb R}(R\circ B_{16}^m)
\le 26\,024\,D_{\mathbb R}(R\circ I_{16}^m).
$$

[Eight-address bit bound](Lifting/Index/SpacedRealDegree.lean#L69) · [Balanced Index](Lifting/Index/SpacedRealDegree.lean#L96) · [Unrestricted Index](Lifting/Index/SpacedRealDegree.lean#L110) · [CNF specialization](Lifting/ProofComplexity/IndexLifting.lean#L98) · [Factor 3072 with 256 entries](Lifting/Index/RealDegree.lean#L75)

**Applications**

- **Algebraic tilings.** Every algebraic tiling of $R\circ I_{16}^m$ over $\mathbb F$ has [total rank at least $2^{\lfloor d_{\mathbb F}(R)/4\rfloor}/6$](Lifting/Index/ConstantIndex.lean#L48).
- **Monotone computation.** For every $n\ge 2^{70}$, [a single monotone Boolean function](Lifting/Monotone/RealGenerationPadding.lean#L68) has a monotone Boolean circuit with at most $4n$ gates. It requires $2^{\Omega(n/\log n)}$ monotone real formula leaves, $\Omega(n/\log n)$ monotone real circuit depth and $2^{\Omega(n/\log n)}$ [monotone span program rows over every field](Lifting/Monotone/GenerationSpan.lean#L45).

## Conical degree

**Approximate conical degree gives an exponential lower bound on approximate nonnegative rank.** A conical junta of degree below $d$ is a nonnegative linear combination of indicators of subcubes fixing fewer than $d$ bits each.

Let $f:\{0,1\}^m\to\mathbb R_{\ge 0}$ have uniform distance at least $\delta$ from every such junta. Let $G$ be [masked inner product](Lifting/Conical/Lifting.lean#L30) on 14 bits with one extra mask bit per player. If a matrix of nonnegative rank $r$ approximates $f\circ G^m$ entrywise to error $0\le\xi<\delta$, then

$$
r\bigl(\lVert f\rVert_2+\xi\bigr)^2\ge 4^d(\delta-\xi)^2,
$$

where $\lVert f\rVert_2$ is the root mean square under the uniform distribution. The [general rank theorem](Lifting/Conical/Rank.lean#L222) applies to any balanced gadget admitting the required [weighted conical decomposition](Lifting/Conical/Local.lean#L208).

**Four-bit gadget.** With just two input bits per player, [positive recovery](Lifting/FourBit/Recovery.lean#L101) gives a single exact nonnegative subcube expansion on all output fibers. The pointwise weighted cost is bounded by $\lVert u\rVert_{1.99}\lVert v\rVert_{1.99}$. The [four-bit rank theorem](Lifting/FourBit/Rank.lean#L103) gives the inequality above with $4^d$ replaced by $\gamma^{2d}$, where [the verified gain](Lifting/FourBit/Scale.lean#L38) satisfies $\gamma\ge 1+8^{-65536}$. See the [proof guide](Lifting/FourBit/README.md).

**Applications**

- **Nondeterministic communication.** With ordinary 16-bit inner product, covering even [one prescribed fiber](Lifting/Conical/IP16.lean#L29) by sound rectangles requires at least $2^d$ rectangles if the target word needs a certificate of size $d$. Rectangles may overlap. This gives [at least $d$ nondeterministic bits](Lifting/Conical/Nondeterministic.lean#L32) for the forced answer.
- **Max 3-XOR.** For each fixed $0<\varepsilon<1$, every [common LP relaxation](Lifting/Conical/XORRelaxation.lean#L36) achieving factor $2-\varepsilon$ needs [$2^{\Omega_\varepsilon(N)}$ inequalities](Lifting/Conical/Max3XOR.lean#L78) on $N$ variables. At factor two, [$2\binom{N}{3}$ inequalities suffice](Lifting/Conical/XOREndpoint.lean#L45).

## Sum of squares

**A constant relative sum-of-squares gap at linear degree lifts to exponential PSD rank with a constant-size gadget.** Let $k\ge 1$ and let $f:\{0,1\}^n\to[0,M]$ have degree at most $2(k-1)$. Suppose a linear functional $\Lambda$ satisfies

$$
\Lambda(1)=1,\qquad \Lambda(p^2)\ge 0\quad(\deg p<k),\qquad \Lambda(f)\le-\delta
$$

for some $\delta>0$. For every positive even $q$ with $qk\ge 32n$, any real PSD factorization of $f\circ B_q^n$ in dimension $r$ satisfies

$$
rM\ge 2^{k/2}\delta.
$$

The [proof](Lifting/SoS/README.md) builds one weighted Gram matrix per address, then keeps the principal block indexed by sets of size below $k$. The [Fourier error estimate](Lifting/SoS/Lifting.lean#L53) also gives an [approximation theorem](Lifting/SoS/Balanced.lean#L68). If $f$ has uniform distance at least $\delta$ from sums of squares of polynomials of degree below $k$, entrywise error $0\le\xi\le\delta$ gives $r(M+\xi)\ge 2^{k/2}(\delta-\xi)$, with no degree restriction on $f$.

[Balanced Index](Lifting/SoS/Balanced.lean#L46) · [Masked Index](Lifting/SoS/Lifting.lean#L80) · [Approximate masked Index](Lifting/SoS/Approx.lean#L51)

**Application to Max 3-XOR.** For each fixed $0<\varepsilon<1$, every [common SDP relaxation](Lifting/SoS/SDP.lean#L34) achieving factor $2-\varepsilon$ on $N$ variables needs [matrix dimension $2^{\Omega_\varepsilon(N)}$](Lifting/SoS/SDP.lean#L90). The proof includes the [SoS gap](Lifting/SoS/XORGap.lean#L129) and the [passage from an arbitrary affine slice of the PSD cone to slack factorizations](Lifting/SoS/SDP.lean#L67), including slices with no positive definite point.

**Related work.** The Gram matrix argument builds on ideas of Pravesh K. Kothari and Andrew D. Lin in [*Exponential Lower Bounds on Semidefinite Programming Relaxations for CSPs*](https://eccc.weizmann.ac.il/report/2026/355/). Their [Theorem 2.1 in revision 4](https://eccc.weizmann.ac.il/report/2026/355/revision/4/download/#page=7) gives a $2^{\Omega_\varepsilon(N/\log^2 N)}$ size lower bound for factor $2-\varepsilon$ on Max 3-XOR. It also covers predicates whose satisfying assignments support a pairwise uniform distribution, for any fixed improvement over a random assignment. The [earlier revision 3](https://eccc.weizmann.ac.il/report/2026/355/revision/3/download/#page=3) stated a linear exponent for this broader class. The Lean proof here obtains the linear exponent for Max 3-XOR using a constant number of copies per variable.

## Proof guides

[Communication hierarchy](Lifting/Hierarchy/README.md) · [Arthur–Merlin and zero-tests](Lifting/AM/README.md) · [Unambiguous AM](Lifting/AM/UAM/README.md) · [Bounded multiplicity](Lifting/AM/Bounded/README.md) · [Balanced Index and degree](Lifting/Index/README.md) · [EOL and EOPL](Lifting/Lines/README.md) · [Monotone computation and proof depth](Lifting/Monotone/README.md) · [Conical lifting and LPs](Lifting/Conical/README.md) · [Sum of squares and SDPs](Lifting/SoS/README.md)

## Check the proofs

From the repository root with [elan](https://github.com/leanprover/elan) and Python 3 installed, run

```sh
python3 scripts/cache.py
lake build --wfail --iofail
lake env lean Check.lean
lake env lean CheckCollision.lean
lake env lean CheckPHCC.lean
lake env lean CheckManuscript.lean
```

The first command fetches the needed Mathlib cache files. It is optional. Lake uses the committed toolchain and dependency revisions. [Check.lean](Check.lean) lists the main theorems, prints their axiom dependencies and rejects local theorems that depend on axioms outside `propext`, `Classical.choice` and `Quot.sound`.

[CheckPHCC.lean](CheckPHCC.lean) checks the AND-lift equivalences and the unconditional circuit substitution, then reports the axiom dependencies of 100 declarations. The price hypotheses are arguments to the theorems and appear in their statements.

[CheckManuscript.lean](CheckManuscript.lean) derives the manuscript's bounds of $5\,000c$ bits and degree $40\,000c$ from the stronger theorems and checks intermediate estimates from the paper.

To replay each module’s declarations in the Lean kernel, run `LEAN_NUM_THREADS=1 lake env leanchecker Lifting`.

To explore the results in Lean, open a file in the project and follow a declaration to its definition.

```lean
import Lifting

#check Collision.strict
#check Collision.hierarchy
#check Collision.triple_vs_pair
#check Collision.geometric_gap
#check PHCC.intersection_classification
#check PHCC.intersection_iff
#check PHCC.second_level_iff
#check PHCC.corollary_3
#check PHCC.intersection_lifting
#check PHCC.quantitative_lifting
#check Cslib.Communication.Hierarchy.hierarchy_of_prices
#check Cslib.Communication.Hierarchy.fixed_budget_separation
#check Cslib.Communication.Hierarchy.sigma_two_iff_moments
#check Cslib.Communication.Hierarchy.AM.disj_bounded_multiplicity
#check Cslib.Communication.Hierarchy.AM.disj_unambiguous
#check Cslib.Communication.Hierarchy.AM.zero_test_coefficients
#check Cslib.Communication.Hierarchy.AM.disj_selected_patterns
#check Cslib.Communication.Hierarchy.AM.disj_power
#check Cslib.Communication.Hierarchy.AM.joint_lower_bound
#check Cslib.Communication.Lifting.exists_balanced16_rectangle
#check Cslib.Communication.Lifting.exists_balanced16_protocol
#check Cslib.Communication.Lifting.Lines.real_of_cbs
#check Cslib.Communication.Lifting.Lines.Host.real_lower
#check Cslib.Communication.Lifting.Lines.Grid.sqrt_lower
#check Cslib.Communication.Lifting.Lines.Grid.sqrt_upper
#check Cslib.Communication.Lifting.Spaced.exists_partition_of_bit_protocol
#check Cslib.Communication.Lifting.Spaced.exists_partition_of_real_protocol
#check Cslib.Communication.Conical.HasSplit.pow_mul_sq_le_card_mul_of_approx_width
#check Cslib.Communication.SoS.balancedIndex_lower_bound
#check Cslib.Communication.SoS.max3XOR_sdp_lower_bound
```

For narrower imports use `Lifting.PHCC`, `Lifting.Hierarchy`, `Lifting.AM`, `Lifting.Index`, `Lifting.Lines`, `Lifting.Conical`, `Lifting.FourBit`, `Lifting.SoS` or `Lifting.Applications`. The project keeps the original declaration names so that theorem references carry over.

## Credits

See [NOTICE](NOTICE) for source revisions and attribution. OpenAI models assisted with the mathematics, exposition, Lean implementation and checks. Lean checks the formal statements. The correspondence to the intended mathematics remains open to review.

[Apache License 2.0](LICENSE)
