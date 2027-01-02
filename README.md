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

**Analytic recovery.** Average a matrix over the pairs of inputs that produce each output word. When does low rank force these averages to have low degree? For a finite surjective Boolean gadget, [one criterion](Recovery/README.md) governs ordinary, nonnegative and PSD rank. Both color graphs must be connected and biregular. The colors can have different probabilities. If the criterion fails, [one rectangle](Recovery/STRENGTHENING.md) witnesses three obstructions.

**Algebraic recovery.** For gadgets balanced on every row and column, [Nullstellensatz lifting over any field](Lifting/Cycle/README.md) holds for all search relations exactly when the real sign matrix has rank at least two.

**Quantum sampling.** [Sparse sums of squares](Recovery/SPARSE.md) connect recovery to the cost of sampling a pair of inputs from a prescribed mixture of fibers. The [two-way theorem](Recovery/SAMPLING.md) relates qubits exchanged to root degree and logarithmic Fourier support.

**Quantum query-to-communication lifting.** The separate [interactive quantum package](QuantumLifting/README.md) concerns protocols with inputs, rather than distribution generation. For the four-bit gadget, an entanglement-assisted alternating protocol with $r$ messages and $q$ communicated qubits gives a quantum query sampler of its fiber law using $O(r(q+\log(1/\varepsilon)+1))$ phase queries. For partial Boolean functions this yields $O(rq)$, hence $O(q^2)$, bounded-error query complexity. The package does not assert the round-independent linear bound.

## Proof guides

| Topic | Results and proofs |
| --- | --- |
| Real communication and DAGs | [Balanced Index simulation](Lifting/Index/README.md) · [Simultaneous size and depth](THEOREMS.md#simultaneous-size-and-depth) · [Polynomial calculus](PCDAG/README.md) |
| Circuits and proof complexity | [Monotone circuits, formulas and proof depth](THEOREMS.md#circuits-and-proof-depth) |
| Simultaneous recovery | [Shared-factor SoS, local search and conical-list obstruction](THEOREMS.md#simultaneous-four-bit-recovery) |
| Search problems | [End of Line and End of Potential Line](Lifting/Lines/README.md) · [Fixed-label PPP hierarchy](Lifting/Collision/README.md) |
| LPs and SDPs | [Fixed-scope CSPs and the Max-Cut tradeoff](Recovery/STRENGTHENING.md) · [Max 3-XOR](THEOREMS.md#max-3-xor) |
| Communication hierarchies | [Symmetric AND lifts](THEOREMS.md#symmetric-and-lifts) · [Fixed-budget separations](Lifting/Hierarchy/README.md) · [Arthur–Merlin protocols](Lifting/AM/README.md) |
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

The cache step is optional. The root build includes analytic recovery and quantum sampling. [Check.lean](Check.lean) audits local theorems for axioms beyond `propext`, `Classical.choice` and `Quot.sound`. The [recovery script](Recovery/verify.sh) compares five recorded audits and replays the recovery proofs in Lean's kernel.

Use [`import Lifting.All`](Lifting/All.lean) in an ordinary Lean file for the combined library. [`import Lifting`](Lifting.lean) remains available for clients using Lean's `module` system. Individual imports such as `Lifting.Arbitrary` and `Lifting.Sampling` work from the root.

Run the specialized statement checks and a separate kernel replay of the full library with the following commands.

```sh
for file in CheckCycle.lean CheckCollision.lean CheckPHCC.lean CheckManuscript.lean; do
  lake env lean "$file"
done
LEAN_NUM_THREADS=1 lake env leanchecker Lifting
```

The polynomial calculus, rational rank and interactive quantum packages pin their own toolchains.

```sh
(cd PCDAG && bash check.sh)
(cd RationalRank && bash verify.sh)
(cd QuantumLifting && bash verify.sh)
```

[Apache License 2.0](LICENSE) · [Source revisions and attribution](NOTICE)

OpenAI models assisted with mathematics, exposition, Lean implementation and checks. Lean verifies the formal statements. Their correspondence to the intended mathematics remains open to review.
