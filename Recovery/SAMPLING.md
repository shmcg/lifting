# Two-way lifting for quantum sampling

Open [Lifting/Sampling.lean](../Lifting/Sampling.lean) for Theorem 1 of *Sparse sums of squares and quantum sampling*. The Lean namespace is `Arbitrary.Sampling`. The [printed statements](sampling-audit.txt) include both cost definitions and the constructors of the quantum protocol model.

## Statement

Let $g:X\times Y\to\{0,1\}$ be a finite surjective gadget. Each of its two bipartite color graphs must be connected and biregular. Write $R$ for the real rank of the sign matrix $((-1)^{g(x,y)})_{x,y}$. Under independent uniform words the gadget output has law $\nu$. For a probability law $p$ on the Boolean cube, $\mathcal L_g p$ draws a word from $p$, then a uniform pair in that word's fiber.

* $Q_\varepsilon(P)$ is the minimum total qubit cost of a product-start sampler whose output law has total variation distance at most $\varepsilon$ from $P$.
* $U_\varepsilon(p)$ minimizes $d+\log_2 m$ over densities $h=\sum_j p_j^2$ with $\mathbb E_\nu h=1$ and $\operatorname{TV}(p,h\nu)\le\varepsilon$. The roots have degree at most $d$. A **single** set of $m$ Walsh characters supports all roots.
* $S_\varepsilon(p)$ makes the same minimization with at most $m$ characters **per root**.

For $0\le\varepsilon<1$ and $0<\eta<1-\varepsilon$, [`two_way`](../Lifting/Sampling.lean) gives one constant $C_g>0$ for all word lengths and all laws. Its three conclusions are

$$
\begin{aligned}
U_{\varepsilon+\eta}(p)
 &\le C_g\big(Q_\varepsilon(\mathcal L_g p)+\log_2(2/\eta)\big),\\
Q_\varepsilon(\mathcal L_g p)
 &\le \left\lceil\max(1,\log_2 R)U_\varepsilon(p)\right\rceil,\\
Q_{\varepsilon+\eta}(\mathcal L_g p)
 &\le C_g\big(S_\varepsilon(p)+\log_2(2/\eta)\big).
\end{aligned}
$$

[`S_le_U`](../Lifting/Sampling/Costs.lean) also gives the first line for $S$. The [selector and five-by-five examples](../Lifting/Sampling.lean) check both the unit coefficient for the four-bit selector and a gadget with one color of probability $2/5$.

[`recover_uniform`](../Lifting/Sampling/Reverse.lean) replaces $\mathcal L_g p$ in the first line by any target $P$ with uniform word marginals and $p=g^n_*P$. The approximating sampler can have arbitrary marginals. The upper bounds [`joint_to_protocol` and `individual_to_protocol`](../Lifting/Sampling/Forward.lean) only need surjectivity.

## Model and cost conventions

[State.lean](../Lifting/Sampling/State.lean) defines `Prepared`, an inductive relation between a number of qubits and a complex amplitude matrix. The initial state is a pair of unit vectors in tensor product. Either party may apply a complex linear isometry for free. A transmission moves a tensor factor of dimension at most $2^c$ to the opposite party and adds $c$ to the cost. The direction may change any finite number of times. Private workspaces are arbitrary finite registers.

[Protocol.lean](../Lifting/Sampling/Protocol.lean) defines `CanSample`. Both parties measure in local standard bases and apply arbitrary deterministic labels. Labels can discard private registers. There are no inputs, free shared coins or prior entanglement. The formal model uses purified, fixed-schedule operations. Equivalence with other machine descriptions, such as adaptive instruments and general circuits, is outside the formal claim.

[Costs.lean](../Lifting/Sampling/Costs.lean) proves that all three minima are attained. It minimizes the positive integer $2^d m$ before taking its logarithm, so support costs are real-valued and unrounded. The condition $m\ge1$ loses nothing for a normalized density. `DegreeLT (d+1)` is the inclusive degree bound. For complete laws [Variation.lean](../Lifting/Sampling/Variation.lean) identifies the overlap deficit with half the $\ell_1$ distance. For a sublaw we continue to use the overlap deficit while trimming.

## Recovering roots from a sampler

1. [State](../Lifting/Sampling/State.lean) inducts over the actual allowed operations. Local operations preserve the number of product terms in an amplitude expansion. A transfer of $c$ qubits multiplies this number by at most $2^c$.
2. [Protocol](../Lifting/Sampling/Protocol.lean) puts the real and imaginary parts into two private row blocks. After forgetting that flag, the measured law is unchanged. The resulting real matrix $D$ has rank $r\le 2\cdot 2^q$.
3. The [shared factorization](../Lifting/Orthogonal.lean) chooses an orthonormal basis of the row space. [Factors](../Lifting/Sampling/Factors.lean) groups rows by their output labels and forms real PSD factors whose total traces are exactly $1$ and $r$. This obtains the required normalization directly from the amplitude.
4. [Law](../Lifting/Sampling/Law.lean) and [Lift](../Lifting/Sampling/Lift.lean) define and verify fiber conditioning, pushforward, and total variation preservation. [Trim](../Lifting/Sampling/Trim.lean) deletes heavy rows and columns at threshold $K=4/\eta$. Their cost in target overlap is at most $2/K=\eta/2$ by uniformity of the target marginals. The resulting density factors have trace product at most $K^2r$.
5. [Sparse recovery](SPARSE.md) and [Cutoff](../Lifting/Sampling/Cutoff.lean) give Fourier error at most $\eta/8$, followed by joint-support compression at additional integrated error $\eta/8$. [Normalize](../Lifting/Sampling/Normalize.lean) fills a deficit with a constant square or scales away excess. The total overlap loss from approximation and normalization is at most $\eta/2$. At most one additional character is needed.
6. [Reverse](../Lifting/Sampling/Reverse.lean) combines these bounds, first for an exhibited protocol and then at the minimum. The logarithmic estimate includes the integer rounding of both degree and support.

## Building a sampler from roots

For roots with joint support $U$, [Rank](../Lifting/Sampling/Rank.lean) expands a lifted character on $T\in U$ with one index per active coordinate. The left factors are shared by every root. The matrix with entries $p_j(g^n(x,y))/\sqrt{|X|^n |Y|^n}$ has rank at most $|U|\max(2,R)^d$. [Simulation](../Lifting/Sampling/Simulation.lean) checks its normalization and measured law. Alice can prepare the compressed matrix, send one register and let Bob apply the row-space isometry. Only Bob needs the private root index.

The individual-support proof uses a different intermediate estimate from the note. [BiasBasis](../Lifting/Sampling/BiasBasis.lean) uses the centered sign and its dual for each coordinate. A root with $m$ Walsh frequencies expands only on their downward closure, of size at most $m2^d$. [Bias](../Lifting/Sampling/Bias.lean) obtains the total squared Fourier-norm budget $m^2D_g^d$ for a normalized density. Reusing joint compression, normalization and [base-two rounding](../Lifting/Sampling/Log.lean) gives the stated logarithmic cost in [Forward](../Lifting/Sampling/Forward.lean). This proof does not require the sharper intermediate sample count in the note.

## Verification

Follow the [reproduction instructions](README.md#reproduction) to build the package and replay the recovery declarations. [CheckSampling.lean](CheckSampling.lean) prints definitions, theorem statements and 33 axiom checks. The companion [audit](sampling-audit.txt) records the output. No theorem takes a protocol-to-rank equivalence, an SOS recovery result or a sampling reduction as an unproved assumption.
