# Two-way quantum lifting for the four-bit gadget

Start at [Quantum/TwoWay.lean](Quantum/TwoWay.lean). Lean's printed types and axiom lists are in [axioms.txt](axioms.txt). This package supersedes the bounded initial support argument in Quantum/Main.lean.

## Main theorems

Fix n coordinates. Each player has a word over Fin 4. Apply SOSLift.Gadget.bit coordinatewise to get z, an n-bit word. For a protocol with conditional output probabilities P(a,x,y), law P z is the average over all pairs with gadget value z. Each fiber has size 8^n. The exact fiber identity is in Quantum/Star.lean.

* **Quantum.two_way_sampling** gives one algorithm for every fiber. For r alternating nonempty messages totaling q qubits and any ε > 0 it uses at most min(n, L r (q + ⌈log₂(1/ε)⌉₊ + 1)) queries. The natural ceiling is clipped at zero. L is universal. On every z the probability of every subset of the answer alphabet differs from its target by at most ε. This is total variation distance. There is no postselection.
* **Quantum.two_way_lifting** gives a query algorithm for any partial Boolean function f with promise S. Assume the protocol answers f(g(x,y)) with probability at least 2/3 on every promised pair. The algorithm succeeds with probability at least 2/3 on every promised z using Q ≤ C r q and Q ≤ C q² queries. C is universal.
* **Quantum.two_way_lower_bound** gives the equivalent lower-bound formulation. If every such query algorithm costs at least m, then m ≤ C r q and m ≤ C q².

The constants are uniform over every finite initial entangled state, finite private workspace, finite public coin and finite nonempty output alphabet. In particular, for bounded r the sampling cost is O(q + log(1/ε)) when ε < 1/2. The general proof retains the message factor. It does not establish the finer sum over prefix communication costs or a round-independent linear bound.

## Formal models

[Quantum/Complex.lean](Quantum/Complex.lean) defines Comm.Protocol and Interaction. A fixed sequence of positive-length transmissions alternates speakers. The active party at the end outputs a single answer. The first coordinate is the initial speaker's input. In the history expansion the state coefficient at (i,j) is the sum over h of A(i,h) B(j,h). A message index joins h coherently. Local Gram equalities express the isometry condition on the reachable columns for each private input. Equal Gram matrices make the map taking each old column to the matching new column well-defined and norm preserving on their span. The initial matrix a is an arbitrary unit bipartite vector with the passive register in a basis of size at most 2^s.

Quantum.Entangled existentially quantifies s. Quantum.Public allows a finite probability mixture of these protocols with the same r and q, each schedule fixed independently of x and y. A singleton coin is covered by Entangled.public. There is no joint list of both parties' private outputs. No infinite-dimensional or variable-stopping-time model is assumed.

[Quantum/Circuit.lean](Quantum/Circuit.lean) defines Run. Free steps preserve the Gram matrix across all oracle inputs, so one isometry works for all inputs. Padding permits unitary extension. A phase step uses parity on a basis-dependent subset of size at most k and charges k. Run.step in Coins.lean shows how to peel off one query at a time. A one-element subset applies the usual bit phase and the empty subset applies the identity. Output uses squared real amplitudes and a deterministic labeling. Workspace and input-independent computation are free. The interpretation in terms of standard isometries is explanatory. The package uses these Gram and phase definitions directly and contains no external gate-library compiler.

## Proof guide

1. Star0 and Star give the common observation space, the sign action and the uniform-fiber law. Complex proves the bridge from complex amplitudes to real positive semidefinite histories.
2. Bands, Pull, Regular and Envelope prove directional estimates on the homogeneous parts of local frames. These estimates hold in matrix order. The low-degree approximation and the exact frame share a workspace.
3. Cost, Cross, Test and Joint control the two frames together. The three-lines proof bounds one factor off the real axis while keeping the other on it. The result controls the joint vector error using the pairing of the two positive matrix bounds. Translate converts this into a phase-query step.
4. In Interactive, the initial bounds are ρ + I/d and I for initial density ρ on a d-dimensional space. Their pairing is 2. A b-qubit message multiplies the pairing by 4^b. The induction controls the pairing times 4 raised to the remaining communication cost. This is where the dependence on the initial dimension disappears.
5. Scale and Entangled give the uniform accuracy estimate. Output measures the final state and bounds all events. Coins combines public branches coherently. Cap proves the n-query alternative. Boost proves the three-run majority calculation. TwoWay assembles the public statements.

## Reproduction and provenance

Use Lean 4.37.0-rc2 with the pinned Mathlib revision in lakefile.toml. Run ./verify.sh with network access for Lake dependencies. The enclosed logs were obtained using the Lean executable with the pinned dependencies on the search path. All package proof modules were compiled with autoImplicit disabled and warnings treated as errors. Check.lean prints types and axioms. Replay.lean imports the external dependencies once and replays the package declarations in the kernel. Its unsafe entry point runs the checker only. No theorem imports it.

The Lifting modules are the required subset of the balanced recovery sources from arbitrary-recovery-lean.zip and the four-bit gadget from shmcg/lifting. The gadget module header was adapted for single-part replay. NOTICE is inherited from the larger source distribution and mentions additional modules outside this subset. The finite character orthogonality calculation in Cap.lean reuses the private calculation in SOSBasic.lean.
