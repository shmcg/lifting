# Two-way quantum lifting for the four-bit gadget

Import [`Lifting.Quantum`](../Quantum.lean) for the [main theorems](TwoWay.lean). An interactive protocol receives inputs $x,y\in\{0,1,2,3\}^n$. A query algorithm sees only the word $z=G^n(x,y)$ through phase queries to its bits, where $G$ is the [four-bit gadget](../FourBit/Gadget.lean).

For protocol output probabilities $P(a,x,y)$, the target [law](Output.lean) averages over the $8^n$ pairs in each fiber,

$$
\operatorname{law}(P,z)(a)=8^{-n}\sum_{G^n(x,y)=z}P(a,x,y).
$$

The [distribution generation theorem](../../Recovery/SAMPLING.md) starts with no private inputs and asks how many qubits the players must exchange to sample a pair of words.

## Main theorems

Let $r$ be the number of alternating, positive-length messages and $q$ their total length in qubits. The protocol may use finite prior entanglement and finite public randomness.

- **`Quantum.two_way_sampling`** gives a single algorithm for all fibers. For every $\varepsilon>0$ it uses at most $\min\{n,Lr(q+\lceil\log_2(1/\varepsilon)\rceil_++1)\}$ phase queries. The ceiling is clipped at zero. For every $z$ and every event in the answer alphabet, the output probability differs from the target by at most $\varepsilon$. This is total variation error, with no postselection.
- **`Quantum.two_way_lifting`** applies when the protocol computes $f(G^n(x,y))$ with probability at least $2/3$ on every promised pair. The query algorithm computes $f(z)$ with the same success guarantee on every promised word using $Q\le Crq\le Cq^2$ queries.
- **`Quantum.two_way_lower_bound`** packages the converse inequality. A query lower bound $m$ forces $m\le Crq$ and $m\le Cq^2$.

The universal constants $L,C$ are independent of the initial state dimension, private workspace, public coin size and finite answer alphabet. For bounded $r$ the Boolean query bound is linear in $q$. The general bound retains a factor of $r$.

## Formal models

[`Quantum.Comm.Protocol` and `Interaction`](Complex.lean) use a fixed schedule. The first input belongs to the initial speaker. The final active party produces one answer. In the history expansion the state coefficient at $(i,j)$ is $\sum_h A(i,h)B(j,h)$. Sending a message extends the history index $h$ coherently. Local Gram equalities express the isometry condition on the reachable columns for each private input.

The initial bipartite vector has unit norm and the passive register has dimension at most $2^s$. [`Quantum.Entangled`](Entangled.lean) quantifies existentially over $s$. [`Quantum.Public`](TwoWay.lean) takes a finite mixture of these protocols. All branches have the same $r,q$, but each may choose its own initial state and input-independent schedule. A singleton coin includes the entangled model.

In [`Quantum.Run`](Circuit.lean), free steps preserve the Gram matrix across all oracle inputs, so one isometry works for all of them. A phase step applies parity on a basis-dependent subset of size at most $k$ and costs $k$ queries. [`Run.step`](Coins.lean) separates one query at a time. A singleton subset gives the usual bit phase and an empty subset gives the identity. Output uses squared real amplitudes and a deterministic labeling.

## Proof guide

1. [Star0](Star0.lean) and [Star](Star.lean) construct the common observation space and prove the fiber identity. [Complex](Complex.lean) converts complex amplitudes to real positive semidefinite histories.
2. [Frame](Frame.lean) uses [balanced smoothing](../Balanced/SOSEnd.lean) to place the exact local frames and their low-degree approximations in one workspace. [Bands](Bands.lean) through [Envelope](Envelope.lean) give directional bounds in matrix order.
3. [Cross](Cross.lean) and [Joint](Joint.lean) control the two frames together. The three-lines argument moves one factor off the real axis while keeping the other on it. [Translate](Translate.lean) converts the resulting approximation into a phase-query step.
4. [Interactive](Interactive.lean) starts with matrix bounds $\rho+I/d$ and $I$ for an initial density $\rho$ in dimension $d$. Their pairing is $2$ for every $d$. Each $b$-qubit message multiplies the pairing by $4^b$. This removes the dependence on initial dimension from the [bounded-support argument](Main.lean).
5. [Entangled](Entangled.lean) obtains the uniform error estimate. [Output](Output.lean) bounds every event, [Coins](Coins.lean) combines public branches coherently and [Cap](Cap.lean) gives the $n$-query alternative. For Boolean functions [Boost](Boost.lean) uses majority on three independent runs to recover success $2/3$.

## Verification

From the repository root, `lake build Lifting.Quantum` builds the proof and `lake env lean Recovery/CheckQuantum.lean` prints the [theorem statements and axioms](../../Recovery/quantum-audit.txt). The [shared verification script](../../Recovery/verify.sh) compares this output with the recorded audit and replays the proofs in Lean's kernel. See the [root build instructions](../../README.md#check-the-proofs) and [source attribution](../../NOTICE).
