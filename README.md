# Lifting in communication complexity

Lean 4 formalizations by Sam McGuire, built on [CSLib-frontier](https://github.com/cslib-community/cslib-frontier).

A lifting theorem turns a lower bound for a problem on Boolean words into a communication lower bound. Replace each bit by the output of a two-party gadget. How small can the gadget be, and which properties of the original problem survive?

**[Theorem index](THEOREMS.md)** · [Proof guides](#proof-guides) · [Build and verification](#check-the-proofs)

## Four bits suffice

Alice holds two signs $x_0,x_1$. Bob chooses an address $i$ and a sign $b$. The [gadget](Lifting/FourBit/Gadget.lean) returns $b x_i$. With just **two bits per player** and one copy per coordinate, the same gadget gives four exponential lower bounds.

| Lower bound $d$ on the original problem | Lower bound for the lift |
| --- | --- |
| Nullstellensatz degree over any field | [Total algebraic tiling rank](Lifting/FourBit/Algebra/Lifting.lean) at least $\Gamma^d$ for an absolute $\Gamma>1$ |
| Conical degree | [Approximate nonnegative rank](Lifting/FourBit/Rank.lean) at least $2^{\Omega(d)}$ |
| Sum-of-squares root degree | [Approximate PSD rank](Lifting/FourBit/SoS/Statement.lean) at least $2^{\Omega(d)}$ |
| Threshold degree of a partial symmetric function | [Sign rank](Lifting/FourBit/Signed/ThresholdDegree.lean) at least $2^{\lfloor d/9\rfloor}$ |

The two approximation bounds apply to functions taking values in $[0,1]$, even at sublinear degree. The error on the lift must be smaller by a fixed positive amount than the best uniform error below degree $d$. The [four-bit SoS proof](Lifting/FourBit/SoS/README.md) specializes balanced recovery and bounds Fourier $\ell_1$ error linearly in PSD rank. See the [precise bounds](THEOREMS.md#four-bit-lifting) for the dependence on this gap.

## Which gadgets work?

**[Analytic recovery](https://shmcg.github.io/papers/recovery-theorems.pdf).** Average a matrix over the pairs of inputs that produce each output word. When does low rank force these averages to have low degree? For a finite surjective Boolean gadget, [one criterion](Recovery/README.md) governs ordinary, nonnegative and PSD rank. Both color graphs must be connected and biregular. The colors can have different probabilities. If the criterion fails, [one rectangle](Recovery/STRENGTHENING.md) witnesses three obstructions.

[`Lifting.Revision`](Lifting/Revision.lean) proves the sharp threshold for positive recovery with prefactor one, exponential separations in both directions between the query and communication partition bounds for relations, and PSD rank bounds for clique slacks. The [proof guide](Recovery/REVISION.md) maps the January 2 paper to the Lean statements and gives the commands to check them.

**Algebraic recovery.** For gadgets balanced on every row and column, [Nullstellensatz lifting over any field](Lifting/Cycle/README.md) holds for all search relations exactly when the real sign matrix has rank at least two.

**Quantum sampling.** [Sparse sums of squares](Recovery/SPARSE.md) connect recovery to the cost of sampling a pair of inputs from a prescribed mixture of fibers. The [two-way theorem](Recovery/SAMPLING.md) relates qubits exchanged to root degree and logarithmic Fourier support.

**Interactive quantum lifting.** For the four-bit gadget, a [protocol with inputs](Lifting/Quantum/README.md) can use prior entanglement and public coins. Given $r$ alternating messages totaling $q$ qubits, a quantum query algorithm samples the protocol's output on a uniformly random input pair in any requested fiber. It uses $O(r(q+\log(1/\varepsilon)+1))$ phase queries for total variation error $0<\varepsilon<1$. For partial Boolean functions the [bounded-error query bound](THEOREMS.md#interactive-quantum-lifting) is $O(rq)$, hence $O(q^2)$.

## Proof guides

| Topic | Results and proofs |
| --- | --- |
| Real communication and DAGs | [Balanced Index simulation](Lifting/Index/README.md) · [Simultaneous size and depth](THEOREMS.md#simultaneous-size-and-depth) · [Polynomial calculus](PCDAG/README.md) |
| Circuits and proof complexity | [Monotone circuits, formulas and proof depth](THEOREMS.md#circuits-and-proof-depth) |
| Simultaneous recovery | [Shared-factor SoS, local search and conical-list obstruction](THEOREMS.md#simultaneous-four-bit-recovery) |
| Analytic recovery | [Sharp exponent](Lifting/Revision/HCEndpoint.lean) · [Partition bound separations](Lifting/Revision/Partition.lean) · [Clique SDP size and PSD rank](Recovery/REVISION.md) |
| Search problems | [End of Line and End of Potential Line](Lifting/Lines/README.md) · [Fixed-label PPP hierarchy](Lifting/Collision/README.md) |
| LPs and SDPs | [Fixed-scope CSPs and the Max-Cut tradeoff](Recovery/STRENGTHENING.md) · [Max 3-XOR](THEOREMS.md#max-3-xor) |
| Communication hierarchies | [Symmetric AND lifts](Lifting/PHCC/README.md) · [Fixed-budget separations](Lifting/Hierarchy/README.md) · [Arthur–Merlin protocols](Lifting/AM/README.md) |
| Rational rank | [AND decision trees and deterministic protocols](RationalRank/README.md) |

**Scope of the proofs.** The symmetric AND classification assumes tensor prices in characteristics two and three. The fixed-budget separations assume Walsh rigidity. The exponential fixed-scope CSP bounds in the number of variables take the Barak–Chan–Kothari gap as input. The [theorem index](THEOREMS.md) records the hypotheses and links to the Lean statements.

## Check the proofs

Install [elan](https://github.com/leanprover/elan) and Python 3. From the repository root, run

```sh
python3 scripts/cache.py
lake build --wfail --iofail
lake env lean Check.lean
./Recovery/verify.sh
```

The cache step is optional. [Check.lean](Check.lean) audits local theorems for axioms beyond `propext`, `Classical.choice` and `Quot.sound`. The [recovery script](Recovery/verify.sh) compares seven recorded audits and replays the recovery and interactive quantum proofs in Lean's kernel.

Use [`import Lifting.All`](Lifting/All.lean) in an ordinary Lean file for the combined library. [`import Lifting`](Lifting.lean) remains available for clients using Lean's `module` system. Individual imports include [`Lifting.Sampling`](Lifting/Sampling.lean) for generating distributions and [`Lifting.Quantum`](Lifting/Quantum.lean) for protocols with inputs.

Run the specialized statement checks and a separate kernel replay of the full library with the following commands.

```sh
for file in CheckCycle.lean CheckCollision.lean CheckPHCC.lean CheckManuscript.lean; do
  lake env lean "$file"
done
LEAN_NUM_THREADS=1 lake env leanchecker Lifting
```

The polynomial calculus and rational rank packages pin their own toolchains.

```sh
(cd PCDAG && bash check.sh)
(cd RationalRank && bash verify.sh)
```

[Apache License 2.0](LICENSE) · [Source revisions and attribution](NOTICE)

OpenAI models assisted with mathematics, exposition, Lean implementation and checks. Lean verifies the formal statements. Their correspondence to the intended mathematics remains open to review.
