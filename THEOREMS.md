# Theorem index

Lean 4 formalizations by Sam McGuire, built on [CSLib-frontier](https://github.com/cslib-community/cslib-frontier).

A lifting theorem turns a lower bound on a Boolean problem into a communication lower bound by replacing each input bit with a two-party gadget. Lean verifies [four degree-lifting theorems](#four-bit-lifting) for the same gadget, with **two bits per player**.

| Thread | Main results |
| --- | --- |
| [Lifting](#lifting) | [Four-bit lifting](#four-bit-lifting) for Nullstellensatz, conical, SoS and threshold degree, plus [real communication](#real-communication) |
| [Algebraic recovery](#cycles-and-balanced-gadgets) | Nullstellensatz degree to tiling rank over every field, with an exact characterization for balanced gadgets |
| [Analytic recovery](#analytic-recovery-and-its-applications) | A quantitative rectangle obstruction, fixed-scope CSP lower bounds and the additive-error tradeoff for Max-Cut LPs |
| [Sparse SoS recovery](#sparse-sos-recovery-for-arbitrary-gadgets) | Characterization for arbitrary gadgets, with individual and joint Fourier support bounds |
| [Quantum sampling](#two-way-lifting-for-quantum-sampling) | Two-way lifting between quantum communication and SoS root degree plus log Fourier sparsity |
| [Interactive quantum lifting](#interactive-quantum-lifting) | From entanglement-assisted protocols on the four-bit gadget to phase queries on the output word |
| [DAG-like lifting](#dag-like-lifting) | Polynomial calculus degree to rectangle DAG size, and [simultaneous size and depth](#simultaneous-size-and-depth) for comparison DAGs |
| [Communication PH](#communication-ph) | Symmetric AND lifts, fixed-budget separations and Arthur–Merlin protocols |
| [Rational rank](#rational-rank) | AND decision trees and deterministic protocols for arbitrary AND lifts |
| [Applications](#applications) | [Circuits and proof depth](#circuits-and-proof-depth), [search problems](#search-problems), [Max 3-XOR](#max-3-xor) |

**Notation.** In $R\circ G^n$, the players must give a valid answer for the word $z$ with $z_i=G(x_i,y_i)$. Every answer is allowed outside the promise. In Index $I_q$, Alice holds an address in $[q]$ and Bob a $q$-bit table. Balanced Index $B_q$ requires exactly $q/2$ ones. The subscript counts addresses. Logarithms are base two unless specified otherwise. [Build instructions](README.md#check-the-proofs)

## Lifting

### Four-bit lifting

Alice holds two signs $x_0,x_1$. Bob chooses an index $i$ and a sign $b$. The [gadget](Lifting/FourBit/Gadget.lean#L24) returns $G(x,(i,b))=b x_i$. Its four columns read $x_0,x_1,-x_1,-x_0$. This $4\times4$ table is a restriction of the $4\times6$ balanced Index table $B_4$.

The following results use one copy of $G$ per input bit. The middle column links to the Lean statements.

| Degree lower bound $d$ | Lower bound for the lift | Proof guide |
| --- | --- | --- |
| [Nullstellensatz](#nullstellensatz-degree-and-algebraic-tilings) over any field | [Total algebraic tiling rank](Lifting/FourBit/Algebra/Lifting.lean#L28) at least $\Gamma^d$ | [Algebraic recovery](Lifting/FourBit/Algebra/README.md) |
| [Conical](#conical-degree-to-nonnegative-rank) | [Approximate nonnegative rank](Lifting/FourBit/Rank.lean#L100) at least $2^{\Omega(d)}$ | [Positive recovery](Lifting/FourBit/README.md) |
| [Sum of squares](#sos-degree-to-psd-rank) | [Approximate PSD rank](Lifting/FourBit/SoS/Statement.lean#L143) at least $2^{\Omega(d)}$ | [SoS recovery](Lifting/FourBit/SoS/README.md) |
| [Threshold](#threshold-degree-to-sign-rank) for partial symmetric functions | [Sign rank](Lifting/FourBit/Signed/ThresholdDegree.lean#L145) at least $2^{\lfloor d/9\rfloor}$ | [Signed recovery](Lifting/FourBit/Signed/README.md) |

Here $\Gamma>1$ is an absolute constant. The two approximation bounds hold for $0\le f\le1$, even at **sublinear degree**. They require the entrywise error on the lift to be smaller by a fixed positive amount than the best uniform error achievable below degree $d$.

### Nullstellensatz degree and algebraic tilings

For a finite answer set and any field $K$, let $d$ be the least degree of a multilinear partition of unity for $R$. There is one polynomial per answer, zero wherever that answer is invalid, and the polynomials sum to one on the Boolean cube.

For the four-bit gadget, the [total tiling rank](Lifting/FourBit/Algebra/Lifting.lean#L28) of $R\circ G^n$ over $K$ is at least $\Gamma^d$, where $\Gamma=\sqrt{\ell}$ and $\ell>1$ solves $\ell^6=\ell+1$. For total search relations this gives a [deterministic communication lower bound](Lifting/FourBit/Algebra/Lifting.lean#L55) of $d/11$ bits.

| Index gadget | Lower bound certified by degree $d$ |
| --- | --- |
| [Balanced Index with 8 addresses](Lifting/Index/SpacedRealDegree.lean#L69) | At least $d/8$ deterministic bits |
| [Balanced](Lifting/Index/SpacedRealDegree.lean#L96) or [unrestricted](Lifting/Index/SpacedRealDegree.lean#L110) Index with 16 addresses | At least $d/26{,}024$ real comparisons |
| [Unrestricted Index with 256 addresses](Lifting/Index/RealDegree.lean#L75) | At least $d/3{,}072$ real comparisons |
| [Unrestricted Index with 16 addresses](Lifting/Index/ConstantIndex.lean#L48) | Total algebraic tiling rank at least $2^{\lfloor d/4\rfloor}/6$ over $K$ |

### Cycles and balanced gadgets

[Lifting Nullstellensatz Degree by Algebraic Recovery](https://shmcg.github.io/papers/nullstellensatz-lifting.pdf) extends the four-bit argument to a [directed graph on pairs of columns](Lifting/Cycle/Graph.lean). If the graph of $g$ or its transpose contains a cycle, every search relation of Nullstellensatz degree $d$ over $K$ satisfies

$$
\Gamma_{\mathrm{cyc}}^d \le \sum_j \mathrm{rank}_K(M_j)
\qquad\text{and}\qquad D^{\mathrm{cc}}(R\circ g^n) \ge d/27.
$$

The [rank bound](Lifting/Cycle/Corollaries.lean#L45) holds for every valid algebraic tiling, even with repeated answer labels. Here $\Gamma_{\mathrm{cyc}}=\sqrt{\ell}$ for the unique root $\ell>1$ of $\ell^{15}=\ell^3+1$. The four-bit selector uses the same recovery proof with different local weights, giving [a strictly larger base](Lifting/Cycle/Corollaries.lean#L65). The [recovery theorem](Lifting/Cycle/Graph.lean#L82) chooses one product weight for the entire list of matrices. It sums to one on every fiber and gives simultaneous degree bounds with a separate price for each matrix.

**[Balanced gadget characterization](Lifting/Cycle/Characterization.lean#L65).** Suppose every row and column of $g$ has equally many zeros and ones. For any fixed field $K$, the following are equivalent.

1. The matrix with entries $2g(x,y)-1$ has ordinary real rank at least two.
2. Simultaneous weighted recovery holds with base $\Gamma_{\mathrm{cyc}}$.
3. Total tiling rank grows at least exponentially in Nullstellensatz degree for all search relations.
4. Deterministic communication is at least a positive constant times Nullstellensatz degree for all search relations.

The rank condition is also [equivalent to a cycle](Lifting/Cycle/Graph.lean#L104) under balance. When the real rank is one, a [Walsh construction](Lifting/Cycle/Characterization.lean#L36) gives relations of degree at least $2^k$ over every field with protocols of depth at most $4k+2$.

[Proof guide](Lifting/Cycle/README.md) · [Lean statements and axiom checks](CheckCycle.lean)

### Conical degree to nonnegative rank

The conical degree at a given error is the minimum width of a nonnegative combination of subcube indicators approximating $f$. The width is the maximum number of bits fixed by a single term. Suppose every such combination of width below $d$ has uniform error at least $\delta$. If a matrix of nonnegative rank $r$ approximates $f\circ G^n$ entrywise to error $0\le\xi<\delta$, then the [four-bit lifting theorem](Lifting/FourBit/Rank.lean#L100) gives

$$
r(\lVert f\rVert_2+\xi)^2\ge\gamma^{2d}(\delta-\xi)^2.
$$

Here $\lVert f\rVert_2$ is the root mean square under the uniform distribution and the [four-bit gain](Lifting/FourBit/Scale.lean#L71) is $\gamma=1+1/(432\cdot 2^{172800})$. For [masked inner product](Lifting/Conical/Lifting.lean#L30) on 15 bits per player, [the same inequality holds with $\gamma=2$](Lifting/Conical/Rank.lean#L222).

For $0\le f\le 1$ and fixed errors $\xi<\delta$, either gadget gives $r\ge 2^{\Omega(d)}$. The [four-bit proof](Lifting/FourBit/README.md) specializes [positive recovery](Lifting/FourBit/Recovery.lean#L77) to a symmetric pairing of the rows and columns. One nonnegative combination of subcube indicators represents the fiber averages of a nonnegative product simultaneously for all outputs. [General conical lifting](Lifting/Conical/README.md)

**Certificate width.** If a word needs a certificate of size $d$, covering just its fiber requires at least $2^d$ sound rectangles, even with overlaps. This holds for both [15-bit masked](Lifting/Conical/Lifting.lean#L36) and [16-bit ordinary](Lifting/Conical/IP16.lean#L29) inner product, counting bits per player.

### SoS degree to PSD rank

For $f\ge 0$, let $\Delta_d(f)$ be its uniform distance from sums of squares $\sum_j p_j^2$ with $\deg p_j<d$. The degree cutoff applies **before squaring**. [The Walsh characterization](Lifting/FourBit/SoS/Walsh.lean#L133) identifies this cone with the one used in Lean. Assume $d\ge 1$ and entrywise error $0\le\xi<\Delta_d(f)$.

**[Four-bit bound](Lifting/FourBit/SoS/Statement.lean#L92).** Any nonnegative matrix of real PSD rank $r$ approximating $f\circ G^n$ to error $\xi$ satisfies, for absolute constants $c,C>0$,

$$
r\ge \frac{\Delta_d(f)-\xi}{C(\lVert f\rVert_\infty+\xi)}e^{cd}.
$$

The [recovery theorem](Lifting/FourBit/SoS/Statement.lean#L82) gives a sum of squares $q$ of root degree below $d$ with $\lVert\widehat{\Phi M-q}\rVert_1\le Cr e^{-cd}\lVert M\rVert_\infty$ for every nonnegative matrix $M$ of PSD rank $r$. The [proof](Lifting/FourBit/SoS/README.md) specializes the balanced gadget characterization.

For $0\le f\le 1$ and a [fixed positive gap](Lifting/FourBit/SoS/Statement.lean#L143) $\Delta_d(f)-\xi$, this gives $r\ge 2^{\Omega(d)}$ even for **sublinear degree**.

**Balanced Index.** For positive even $q$ with $qd\ge 32n$, the [approximation theorem](Lifting/SoS/Balanced.lean#L68) gives $r(\lVert f\rVert_\infty+\xi)\ge 2^{d/2}(\Delta_d(f)-\xi)$ for the lift by $B_q$. A fixed $q$ suffices for linear $d$. The [exact theorem](Lifting/SoS/Balanced.lean#L46) uses a pseudoexpectation gap. [Proof guide](Lifting/SoS/README.md)

### Simultaneous four-bit recovery

For a finite answer alphabet, let $M_a(x,y)=\operatorname{tr}(A_xB_{y,a})$ use a common real PSD factor $A_x$ of order $r$, with $\sum_a M_a(x,y)\le L$. [Shared-factor SoS recovery](Lifting/FourBit/SoS/Simultaneous.lean) gives SoS approximants $h_a$ of root degree below $d$ with

$$
\sum_a |h_a(z)-\Phi_G(M_a)(z)|\le Cr^2e^{-cd}L
$$

for every $z$, independently of the answer count. [Local search recovery](Lifting/FourBit/SoS/Simultaneous.lean) enforces exact validity with root degree below $d+w$ for answer predicates on at most $w$ bits, retaining the error bound and approximate normalization. It does not assert an unrestricted exactly normalized partition.

The [conical-list obstruction](Lifting/FourBit/ConicalBarrier.lean) constructs a normalized answer family with shared nonnegative rank two. If $32d\le\sqrt n$, every list of conical juntas of width at most $d$ has average summed absolute error at least $3/128$, even without requiring the approximants to sum to one.

### Analytic recovery and its applications

For a finite surjective Boolean gadget $g$, average each matrix $M$ over the fibers $g^n(x,y)=z$. The [analytic recovery theorem](Lifting/Arbitrary/Characterization.lean#L66) characterizes when ordinary, nonnegative and PSD rank control the polynomial degree, conical width and SoS root degree of the resulting function. For matrices bounded by one in absolute value, each guarantee gives cost $O_g(\log(2r/\varepsilon))$ at Fourier $\ell_1$ error $0<\varepsilon<1$, where $r\ge1$ is the corresponding rank. Each holds exactly when both color graphs are connected and biregular.

**[One rectangle, three lower bounds](Lifting/Strengthening/Rectangle.lean#L18).** If the graph criterion fails, then for all sufficiently large $n$ a single rectangle has a fiber average that requires polynomial degree $\Omega_g(\sqrt n)$ and conical width $\Omega_g(n)$ at uniform error $1/64$. At Fourier $\ell_1$ error $1/64$, the same rectangle requires ordinary polynomial degree $\Omega_g(n)$.

**[Fixed-scope CSPs](Lifting/Strengthening/FixedScope.lean#L16).** Start with one Max-$P$ instance of optimum at most $c<1$ and a degree-$2d$ pseudoexpectation of value one, where $d$ is at least the arity. Flip signs consistently by variable, keeping every scope and multiplicity fixed. Any common LP or SDP certifying the bound $c$ for all these sign choices has size $2^{\Omega(d)}$ for fixed arity and $c$. Lean proves the [rank transfer](Lifting/Strengthening/FixedTransfer.lean#L87) and [formulation factorization](Lifting/Strengthening/FixedFactor.lean). The [exponential bound in the number of variables](Lifting/Strengthening/FixedScope.lean#L39) takes the [Barak–Chan–Kothari gap](Lifting/Strengthening/FixedGap.lean#L100) as an explicit hypothesis.

**[Max-Cut with additive error](Lifting/Strengthening/CliqueSemantic.lean#L100).** Select one vertex from each of $n$ blocks of four, form a clique on the selected vertices and leave the others isolated. Let $L(n,a)$ be the minimum number of inequalities in a common LP certifying at most $\lfloor n^2/4\rfloor+a$ cut edges for every selection. Uniformly for $n\ge3$ and $a\ge0$,

$$
\log(L(n,a)+1)=\Theta\!\left(\log n+\frac{n^2}{n+a}\right).
$$

The Lean proof uses natural logarithms. [Subexponential size is possible exactly when](Lifting/Strengthening/CliqueLimits.lean#L39) $a(n)/n\to\infty$.

The [sharp exponent theorem](Lifting/Revision/HCEndpoint.lean) gives prefactor one on arbitrary nonnegative products exactly above the diagonal hypercontractivity threshold. [Two partition bound separations](Lifting/Revision/Partition.lean) show that an additive error loss can be necessary in either direction, even for relations with linearly many answers.

For even cliques the [minimum common SDP order at the exact optimum](Lifting/Revision/CliqueEven.lean) is $3n+1$. For odd $n\ge 3$, allow each slack entry to increase independently by at most $(1-\eta)/4$. The [logarithm of one plus the least PSD rank](Lifting/Revision/RootUpper.lean) is $\Theta(\log n+n\sqrt{\eta})$ uniformly over $0\le\eta\le1$. See the [proof guide for the revision](Recovery/REVISION.md).

[Proof guide](Recovery/STRENGTHENING.md) · [Lean entry point](Lifting/Strengthening.lean) · [Statements and axiom checks](Recovery/strengthening-audit.txt)

### Sparse SoS recovery for arbitrary gadgets

The [recovery library](Recovery/README.md) characterizes which finite Boolean gadgets admit sparse SoS recovery. Both color graphs must be connected and biregular. The two colors may have different probabilities.

Let $f$ be the uniform fiber average of a matrix $M$ with a real PSD factorization. For every $d\ge 0$, [two-sided smoothing](Lifting/Sparse/TwoSided.lean) yields an [approximation by squares](Lifting/Sparse.lean) $q=\sum_j p_j^2$ with $\deg p_j\le d$ and

$$
\sum_S |\widehat{f-q}(S)| \le C e^{-cd} L,\qquad
\sum_j \left(\sum_S |\widehat p_j(S)|\right)^2 \le C 9^d L.
$$

Here $C,c>0$ depend only on the gadget. One may take $L=r\lVert M\rVert_\infty$ for PSD rank $r$. [Sparse recovery](Lifting/Sparse/Recovery.lean) gives an SoS with at most $1+\lceil 9^d e^{cd}\rceil$ Walsh characters per root at twice the error bound. [Joint support](Lifting/Sparse/Joint.lean) controls the union of all root supports in $L_1$ of any chosen law. [Proof guide](Recovery/SPARSE.md) · [Axiom checks](Recovery/sparse-audit.txt)

### Two-way lifting for quantum sampling

How much communication does it take to sample a pair of words? Given a law $\mu$ on Boolean words, its lift $\mathcal L_g\mu$ draws $z\sim\mu$ and then a uniform pair in the fiber $g^n(x,y)=z$. Write $Q_\varepsilon$ for the minimum qubits exchanged to sample within total variation $\varepsilon$, starting with no inputs, shared randomness or entanglement.

For the same connected, biregular gadgets, the [two-way theorem](Lifting/Sampling.lean) relates this cost to sparse sums of squares. Approximate $\mu$ by an SoS density relative to the output law of independent uniform inputs. Minimize $d+\log_2 m$ over approximations within error $\varepsilon$ with root degree at most $d$. In $U_\varepsilon$ one set of $m$ Walsh characters supports **all roots**. In $S_\varepsilon$ each root may use **its own set** of $m$ characters.

For $0\le\varepsilon<1$ and $0<\eta<1-\varepsilon$, with $R$ the real rank of the gadget sign matrix,

$$
\begin{aligned}
U_{\varepsilon+\eta}(\mu)
&\le C_g\bigl(Q_\varepsilon(\mathcal L_g\mu)+\log_2(2/\eta)\bigr),\\
Q_\varepsilon(\mathcal L_g\mu)
&\le \left\lceil\max(1,\log_2 R)\,U_\varepsilon(\mu)\right\rceil,\\
Q_{\varepsilon+\eta}(\mathcal L_g\mu)
&\le C_g\bigl(S_\varepsilon(\mu)+\log_2(2/\eta)\bigr).
\end{aligned}
$$

The middle bound preserves the error and has coefficient one for the four-bit selector. The [recovery bound](Lifting/Sampling/Reverse.lean) also applies to any target with uniform word marginals and output law $\mu$. [Protocol model and proof guide](Recovery/SAMPLING.md) · [Lean audit](Recovery/sampling-audit.txt)

### Interactive quantum lifting

Let $P$ be an alternating protocol on the four-bit gadget with $r$ nonempty messages totaling $q$ qubits, arbitrary finite prior entanglement and finite public randomness. For each $z$, average its output law over uniform pairs $(x,y)$ satisfying $G^n(x,y)=z$. For $\varepsilon>0$, [`Quantum.two_way_sampling`](Lifting/Quantum/TwoWay.lean) gives one query algorithm that approximates this law on every $z$ to total variation error at most $\varepsilon$. Its phase query cost is at most

$$
\min\{n,\,Lr(q+\lceil\log_2(1/\varepsilon)\rceil_++1)\},
$$

where $L$ is universal and the ceiling is clipped at zero. If the protocol computes a partial Boolean function $f\circ G^n$ with success at least $2/3$ on every promised pair, [`Quantum.two_way_lifting`](Lifting/Quantum/TwoWay.lean) gives $Q_{1/3}(f)\le Crq\le Cq^2$ for a universal $C$. Thus a query lower bound $m$ forces $q\ge\sqrt{m/C}$ and $rq\ge m/C$.

[Proof guide](Lifting/Quantum/README.md) · [Lean entry point](Lifting/Quantum.lean) · [Statements and axiom checks](Recovery/quantum-audit.txt)

### Threshold degree to sign rank

Let $f$ be a **partial symmetric sign function** on a nonempty union of Hamming layers. Its threshold degree $d$ is the least degree of a polynomial with the prescribed strict signs. The proof first [extracts $d+1$ alternating layers](Lifting/FourBit/Signed/ThresholdDegree.lean#L126) in increasing order of weight. The gaps between them can be arbitrary.

Sign rank is the least rank of a real matrix with the prescribed strict signs on the lifted promise. The [four-bit lifting theorem](Lifting/FourBit/Signed/ThresholdDegree.lean#L145) gives

$$
\operatorname{signrank}(f\circ G^n)\ge 2^{\lfloor d/9\rfloor}.
$$

For $d>0$, the [rank is also at least two](Lifting/FourBit/Signed/ThresholdDegree.lean#L159). The [simulation](Lifting/FourBit/Signed/Threshold.lean#L27) groups nine coordinates to simulate a nine-address selector while fixing the Hamming weight contributed by the other outputs. The [balanced recovery theorem](Lifting/Balanced/Signed.lean#L288) gives control of both moments with [Fourier gain $3$](Lifting/FourBit/Signed/Nine.lean#L54), which is enough for [layer interpolation](Lifting/FourBit/Signed/Interpolate.lean#L132). For a [larger $252\times192$ gadget](https://shmcg.github.io/papers/recovery-theorems.pdf#page=2), the sign-rank bound is $(\sqrt{84}-1)^d$.

### Real communication

A bit protocol sends one bit at each internal node. A real protocol compares arbitrary private real values. Write $D$ and $D_{\mathbb R}$ for their minimum worst-case depths. For every promise search relation, the [balanced Index simulation](Lifting/Index/Balanced16.lean#L190) gives

$$
D(R\circ B_8^n)\le 3{,}253\,D_{\mathbb R}(R\circ B_{16}^n).
$$

The [simulator](Lifting/Index/README.md) preserves the outer relation with no additive cost in $n$. For [unrestricted Index](Lifting/Index/PromiseSimulation.lean#L141), the corresponding pair is $I_{16},I_{256}$ with factor $22{,}768$. For [subcube answers](Lifting/Index/SubcubeSimulation.lean#L49), including [CNF clause search](Lifting/ProofComplexity/IndexLifting.lean#L54), that factor drops to $775$.

## DAG-like lifting

A DAG can reuse a vertex on many paths. The root covers the full input space, two children cover each internal node, and each sink has one answer valid throughout its region. A rectangle is a product of sets. A triangle is a region $a(x)\ge b(y)$. Size counts vertices.

### Polynomial calculus to rectangle DAGs

[One fixed Index alphabet](PCDAG/PCProof/RectangleLower.lean#L10) works for **every field, input length and degree**, including sublinear degree. If $s$ is the size of a rectangle DAG for $R\circ I_q^n$, then

$$
\mathrm{PC}_K(R)\le 256\lceil\log_2(2s)\rceil.
$$

The [proof](PCDAG/AllDegrees.md) takes $m=32{,}768$ and $q=2m\cdot 2^m$. It derives $1$ from valid subcube indicators by ordinary polynomial calculus without Boolean reduction. The [exponent tradeoff](PCDAG/PCProof/PCTradeoff.lean#L58) lets you choose any integer $a\ge 1$. For an absolute $C$, one alphabet of size at most $2^{Ca}$ then turns degree at least $d>0$ into **more than $2^{ad}$ vertices**.

### Rectangle DAGs to triangle DAGs

For $c\ge 1$, the [balanced Index DAG simulation](Lifting/Triangle/Balanced.lean#L122) proves

$$
\mathrm{TriDAG}(R\circ B_{16}^n)\le 2^c
\quad\Longrightarrow\quad
\mathrm{RectDAG}(R\circ B_8^n)\le 2^{6090c}.
$$

The [stronger statement](Lifting/Triangle/Balanced.lean#L84) fixes one coordinate set $I$ for the whole DAG, with $3\lvert I\rvert+1\le 2^{2833c}$. Each simulated sink identifies a rectangle in an original triangle that realizes every completion outside $I$.

The polynomial calculus theorem uses a different gadget. To apply this simulation directly, we would need a rectangle lower bound for $B_8$.

### Simultaneous size and depth

[Theorem 1.4](https://shmcg.github.io/papers/real-communication.pdf#page=2) preserves size–depth tradeoffs. Suppose a [comparison DAG](Lifting/Triangle/JointModel.lean#L42) for $R\circ B_{16}^n$ has $s$ vertices, at most $b$ comparisons per local tree path, and at most $h$ comparisons along any syntactic path from the root. The [Lean theorem](Lifting/Triangle/Joint.lean#L66-L80) gives **one [rectangle DAG](Lifting/Triangle/JointDepth.lean#L36)** for $R\circ B_8^n$ satisfying both bounds

$$
\mathrm{size}\le (2s\,2^b)^{19521},\qquad \mathrm{depth}\le 19520h.
$$

The DAG reads only a fixed set of at most $(2s\,2^b)^{8499}$ coordinates. Each sink answer works for every completion of the other lookup bits. The proof sends the seed once per block, giving larger constants than in the paper.

[Triangle DAGs](Lifting/Triangle/Joint.lean#L93-L96) use one comparison per internal vertex. A [real protocol](Lifting/Triangle/JointModel.lean#L116) uses one vertex for the entire tree. [Routing the rectangle covers](Lifting/Triangle/JointRouting.lean#L52) then gives a deterministic bit protocol of depth at most $19520h$.

## Communication PH

### Symmetric AND lifts

Let $f_n(z)=F_n(\lvert z\rvert)$ and $M_f(x,y)=f_n(x\wedge y)$. Here $\mathrm{PH}^{\mathrm{cc}}$ uses constant-depth, quasipolynomial-size circuits over rectangle tests, and $\mathrm{AC}^0$ uses constant-depth, polynomial-size Boolean circuits with unbounded fan-in. Both models are nonuniform.

**Assuming [tensor prices](Lifting/PHCC/Geometry.lean#L199-L203) in characteristics two and three**, the [classification](Lifting/PHCC/Classification.lean#L89) and [second-level theorem](Lifting/PHCC/SecondLevel.lean#L235) give

$$
M_f\in\mathrm{PH}^{\mathrm{cc}}
\quad\Longleftrightarrow\quad f\in\mathrm{AC}^0
\quad\Longleftrightarrow\quad M_f\in\Sigma_2^{\mathrm{cc}}\cap\Pi_2^{\mathrm{cc}}.
$$

Equivalently, for some polylogarithmic $u$ and all sufficiently large $n$, the [weight profile](Lifting/PHCC/Central.lean#L235) is constant on $[u(n),n-u(n)]$. Disjointness has this property. Parity and majority of the intersection do not.

For a prime $p$, the [quantitative theorem](Lifting/PHCC/Quantitative.lean#L230) assumes `PHCC.Geometry p` and bounds probabilistic degree by $C_p\log_2(1+\mathrm{prank}_p(M_f))$, with error $1/3$ on both sides. [Paper](https://shmcg.github.io/papers/simpler-phcc.pdf) · [Proof guide](Lifting/PHCC/README.md) · [Lean checks](CheckPHCC.lean)

### Fixed-budget separations

Assuming [Walsh rigidity](Lifting/Hierarchy/Separation.lean#L70), for every fixed $k\ge 2$ the complete $\Pi_k$ formula on $N$ bits per player has $\Pi_k^{\mathrm{cc}}$ cost $O(\log N)$ and $\Sigma_k^{\mathrm{cc}}$ cost $\Omega_k((\log N)^{2k/(2k-1)})$ infinitely often. At level two this gives exponent $4/3$ for [square Tribes](Lifting/Hierarchy/Separation.lean#L91).

[Padding](Lifting/Hierarchy/Budgets.lean#L44) separates the two sides at every fixed budget $O((\log N)^a)$ for positive integers $a$. The family may depend on $a$. Separating the full classes would require one family hard for every such budget. The [proof guide](Lifting/Hierarchy/README.md) also gives the route from rectangle prices to rigidity.

### Arthur–Merlin communication

- **Unconditional.** [Disjointness has polylogarithmic AM cost](Lifting/AM/Collapse.lean#L132) if and only if AM simulates every fixed PH level with polynomial overhead.
- **Bounded multiplicity.** Suppose a cost-$c$ protocol for Disjointness has error $1/3$ and at most $k\ge 1$ accepting labels per disjoint pair on each public tape. Then [$n\le 10^{35}(c+1)^4k^{10}$](Lifting/AM/Bounded/Uniform.lean#L61). Setting $k=1$ gives [$\Omega(n^{1/4})$ for unambiguous AM](Lifting/AM/UAM/Uniform.lean#L21).
- **Conditional.** Walsh rigidity gives [lower bounds as soundness decreases](Lifting/AM/Precision.lean#L87). With an additional coding hypothesis, [square Tribes and its complement](Lifting/AM/Tribes.lean#L93) both require $\Omega((\log N)^{3/2})$ bits at constant error for infinitely many side lengths $N$.

The [AM proof guide](Lifting/AM/README.md) covers [witness patterns](Lifting/AM/WitnessDisj.lean#L40), Möbius zero-tests and the remaining constant-error Disjointness question.

## Rational rank

Here $f$ is **any Boolean function** on subsets of a finite set. Write $F(X,Y)=f(X\cap Y)$. Its rational rank $R$ is the least common rank bound for two complex matrices whose supports are exactly the zero and one entries of $F$, respectively.

[RR.rationalRankAND](RationalRank/RR.lean#L100) bounds the AND decision tree depth of $f$ by a polynomial in $\log_2(2R)$, independently of the number of variables. Each AND query costs two bits, giving a [deterministic protocol](RationalRank/RR.lean#L151) for $F$. The [proof guide](RationalRank/README.md) gives explicit exponents and identifies which single-copy results from the [paper](https://shmcg.github.io/papers/rational-rank-for-and-functions.pdf) Lean verifies.

## Applications

### Circuits and proof depth

- **Monotone circuit size.** [An explicit binary span predicate](PCDAG/PCProof/WalshLayout.lean#L82) on $L$ bits requires $2^{\Omega(L)}$ fan-in-two monotone gates at every sufficiently large length. The [proof](PCDAG/README.md) uses expansion, Tseitin degree over the rationals and the [linear-degree lifting theorem](PCDAG/PCProof/Lifting.lean#L89).
- **Formulas and span programs.** [One monotone function](Lifting/Monotone/RealGenerationPadding.lean#L68) has a Boolean circuit of size at most $4n$ but needs $2^{\Omega(n/\log n)}$ monotone real formula leaves and as many monotone span program rows over every field. Its monotone real circuit depth is $\Omega(n/\log n)$.
- **Proof depth.** A family of [CNFs of width at most 27](Lifting/Pebbling/PTCProofDepth.lean#L45) has [linear-length Resolution refutations](Lifting/Pebbling/PTCProofDepth.lean#L54) and requires $\Omega(N/\log N)$ depth in [Stabbing Planes](Lifting/Pebbling/PTCProofDepth.lean#L114) and [binary semantic Cutting Planes](Lifting/Pebbling/PTCProofDepth.lean#L122) on $N$ variables. [Proof guide](Lifting/Monotone/README.md)

### Search problems

[Critical block sensitivity](Lifting/Lines/Transfer.lean#L39) gives real communication lower bounds even at constant algebraic degree. For the [two graph families](Lifting/Lines/README.md) on $N$ vertices, the communication bounds use $B_{16}$ and the degree bounds hold over every field.

| Problem | Real communication | Algebraic degree |
| --- | --- | --- |
| End of Line | [$\Omega(N/(1+\log N)^3)$](Lifting/Lines/HostBounds.lean#L88) | [Exactly one](Lifting/Lines/HostBounds.lean#L105) |
| End of Potential Line, multiple paths allowed | [$\Theta(\sqrt N)$](Lifting/Lines/GridBounds.lean#L47-L65) | [At most four](Lifting/Lines/GridDegree.lean#L216) with sink outputs |

**Fixed-label PPP.** For every $k\ge 2$, [collision protocols](Lifting/Collision/Hierarchy.lean#L25-L31) satisfy $\mathrm{PPP}^{\mathrm{cc}}_k\subsetneq\mathrm{PPP}^{\mathrm{cc}}_{k+1}$. For $N=2^\ell$ possible images, finding $k+1$ indices with equal images among $kN+1$ indices costs $O_k(\log N)$ at arity $k+1$ and $\Omega_k(N^{1/3})$ at arity $k$. The [model](Lifting/Collision/README.md) fixes the answer for each colliding tuple in advance.

### Max 3-XOR

For fixed $0<\varepsilon<1$, factor $2-\varepsilon$ requires $2^{\Omega_\varepsilon(N)}$ inequalities in a [common LP relaxation](Lifting/Conical/Max3XOR.lean#L78) and exponential matrix dimension in a [common SDP relaxation](Lifting/SoS/SDP.lean#L90). At factor two, [$2\binom{N}{3}$ LP inequalities suffice](Lifting/Conical/XOREndpoint.lean#L45). The Gram matrix argument builds on [Kothari and Lin](https://eccc.weizmann.ac.il/report/2026/355/).
