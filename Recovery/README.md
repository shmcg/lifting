# Analytic recovery and its applications

For the [January 2, 2027 draft](https://shmcg.github.io/papers/recovery-theorems.pdf), import [`Lifting.Revision`](../Lifting/Revision.lean) for the sharp positive recovery threshold, both partition bound separations and the clique PSD results. The [proof guide](REVISION.md) lists the exact statements and [axiom checks](revision-audit.txt).

Import `Lifting.Strengthening` for the quantitative rectangle obstruction, the fixed-scope CSP results and the uniform LP size tradeoff for cliques with isolated vertices.

| Paper | Main Lean declaration | Scope |
| --- | --- | --- |
| Proposition 2.1 | [`Arbitrary.rectangle_obstruction`](../Lifting/Strengthening/Rectangle.lean) | One rectangle witnesses all three bounds |
| Section 8.1 | [`Arbitrary.Fixed.fixed_transfer`](../Lifting/Strengthening/FixedTransfer.lean) and [`fixed_scope_instance`](../Lifting/Strengthening/FixedScope.lean) | Both ranks and both affine formulation models |
| Corollary 8.4 | [`Arbitrary.Fixed.fixed_scope_lower_bounds`](../Lifting/Strengthening/FixedScope.lean) | Takes the published Barak–Chan–Kothari gap as an explicit argument |
| Theorem 8.6(ii) | [`CliqueLP.commonLP_tradeoff`](../Lifting/Strengthening/CliqueSemantic.lean) | Both inequalities and the LP minimum, uniformly for both parities |

See the [proof guide](STRENGTHENING.md), [Lean audit](strengthening-audit.txt) and [reproduction instructions](#reproduction). The [strengthening audit](CheckStrengthening.lean) checks every declaration in the 36 strengthening modules.

## Two-way lifting for quantum sampling

Import `Lifting.Sampling`. [Theorem 1](../Lifting/Sampling.lean) proves all three comparisons between interactive quantum sampling cost, degree plus log joint support, and degree plus log maximum individual support. The gadget may be biased. Its two color graphs must be connected and biregular.

```lean
import Lifting.Sampling

#check Arbitrary.Sampling.two_way
#check Arbitrary.Sampling.recover_uniform
#check Arbitrary.Sampling.selector_two_way
#print axioms Arbitrary.Sampling.two_way
```

| Where to start | What to look for |
| --- | --- |
| [Sampling guide](SAMPLING.md) | Statements, model, loss accounting and proof dependencies |
| [Quantum operations](../Lifting/Sampling/State.lean) and [sampling](../Lifting/Sampling/Protocol.lean) | Product start, local isometries, messages in either direction, private output labels |
| [Costs](../Lifting/Sampling/Costs.lean) | Attained minima and the two SOS support conventions |
| [Recovery](../Lifting/Sampling/Reverse.lean) | From an approximate sampler to a joint-support SOS |
| [Simulation](../Lifting/Sampling/Forward.lean) | Exact error preservation from joint support and approximation from individual support |
| [Sampling audit](sampling-audit.txt) | Public statements, protocol definitions and axiom dependencies |

For protocols with private inputs, [`Lifting.Quantum`](../Lifting/Quantum/README.md) uses the four-bit gadget and balanced smoothing to simulate the protocol's output distribution on each fiber by phase queries. This model allows prior entanglement and public coins.

## Sparse sums of squares for arbitrary Boolean gadgets

Import `Lifting.Sparse`. Start with [the explicit theorem](../Lifting/Sparse.lean) or the [proof guide](SPARSE.md).

| Result | Lean declaration in `Arbitrary.Sparse` |
| --- | --- |
| Two polynomial frames on a common probability space | [`two_sided_smoothing`](../Lifting/Sparse/TwoSided.lean) |
| Root budget, sparse approximation and shifted cutoff | [`analytic_recovery`](../Lifting/Sparse.lean) |
| Sparse recovery at PSD rank scale, with converse | [`sparse_table_iff`](../Lifting/Sparse/Recovery.lean) |
| One common Fourier support, under any output law | [`joint_recovery`](../Lifting/Sparse/Joint.lean) |
| Four-bit selector and biased five-by-five gadget | [`selector_sparse` and `five_sparse`](../Lifting/Sparse/Examples.lean) |

The [sparse audit](sparse-audit.txt) prints the main statements and axiom checks. See [Reproduction](#reproduction) for build and replay commands.

## Original degree-to-rank lifting theorems

Import `Lifting.Arbitrary`. The main declaration is [`Arbitrary.characterization`](../Lifting/Arbitrary/Characterization.lean).
It proves the analytic characterization in Theorem 1 with the balance assumption removed.
[`Arbitrary.strong_characterization`](../Lifting/Arbitrary/Recovery.lean) gives the related one-coordinate and factorization statements.

## Statement

Let $g:X\times Y\to\{0,1\}$ be a finite surjective gadget. For each output $b$, put an edge between row $x$ and column $y$ if $g(x,y)=b$. Keep all vertices on both sides.

**The criterion is that both graphs are connected and biregular.** Within each graph all rows have the same degree and all columns have the same degree. The row degree may differ from the column degree. [Graph.lean](../Lifting/Arbitrary/Graph.lean) defines these properties by counting neighbors and taking the equivalence closure of the edge relation.

Take uniform independent inputs and set
$$
  \Phi_g M(z)=\mathbb E[M(X,Y)\mid g^n(X,Y)=z].
$$
Surjectivity is needed because every word must have a nonempty fiber. [Fiber.lean](../Lifting/Arbitrary/Fiber.lean) proves this formula with the actual size of each fiber. The Walsh coefficients always use uniform measure on the output cube. The bit `false` corresponds to sign $+1$.

Each row of the following table is **individually equivalent** to the criterion. For some $C,c>0$ depending only on the gadget, all $n$, every applicable matrix $M$, and each $d\ge 1$ admit the displayed kind of $q$ with
$$
  \sum_S |\widehat{\Phi_g M-q}(S)|\le C e^{-cd} r\|M\|_\infty.
$$

| Lean predicate | Matrix measure $r$ | Approximant |
| --- | --- | --- |
| [`SignedTable`](../Lifting/Arbitrary/SignedTable.lean) | Ordinary real rank | Polynomial of degree below $d$ |
| [`ConicalTable`](../Lifting/Arbitrary/PositiveTable.lean) | Nonnegative rank | Conical junta of width at most $d$ |
| [`SOSTable`](../Lifting/Arbitrary/LowSOS.lean) | Real PSD rank | Sum of squares of root degree below $d$ |

The positive and PSD statements quantify over every exhibited factorization of size $r$. In particular one may take a shortest factorization. The matrix bound $L$ can be any upper bound on the absolute values of entries. The SOS approximant may depend on $d$.

The criterion is also equivalent to [`ExactTable`](../Lifting/Arbitrary/PositiveTable.lean). For some $1<p<2$ and $\gamma>1$, every nonnegative matrix with a nonnegative factorization of size $r$ admits one expansion in subcube indicators with
$$
 \Phi_g M = \sum_\tau c_\tau C_\tau,\qquad c_\tau\ge 0,\qquad
 \sum_\tau \gamma^{|\tau|} c_\tau C_\tau(z)
 \le r^{1-1/p}\|M\|_p\quad\text{for every }z.
$$
The entry norm uses probability measure. The [factorization bound](../Lifting/Arbitrary/PositiveMatrix.lean) also bounds the cost by the sum of the products of the two factor norms.

`DegreeLT d` means the linear span of functions of fewer than $d$ coordinates, `Conical d` means sums of nonnegative local functions on at most $d$ coordinates, and `SOS d` allows nonnegative linear combinations of squares. These descriptions agree with the usual Boolean cube definitions. For example, a local nonnegative function expands by listing its values on its support.

## A single fixed-error test suffices

[`Low G`](../Lifting/Arbitrary/Low.lean) asks whether a single degree bound, independent of $n$, suffices to approximate all indicator rectangle profiles to uniform error $1/64$. This is another equivalent condition. [`obstruction`](../Lifting/Arbitrary/Obstruction.lean) puts the quantifiers in lower-bound order. If the graph test fails, then for each cutoff there is one rectangle defeating every approximant of that degree.

1. Every recovery conclusion implies `Low`. For the exact positive expansion, discard all terms whose width exceeds the cutoff. For SOS, squaring at most doubles the degree.
2. Starting with a constant word $b^n$, flip each coordinate independently with probability $t$. The expected value of a degree-bounded approximant is a polynomial in $1-2t$. [Interpolation.lean](../Lifting/Arbitrary/Interpolation.lean) fixes the interpolation nodes before $n$ is chosen. Continuity then supplies one $0<t<1$ for which every rectangle probability changes by at most $1/8$.
3. This compares the product of one conditional law with the product of a mixture of both laws. Distinct one-sided marginals become distinguishable under repetition since their [Hellinger affinity](../Lifting/Arbitrary/NecProduct.lean) decays geometrically. Thus the two colors have equal marginals, which must be uniform.
4. A disconnected color supplies a nonconstant common sign on the two sides. The sign correlation is one on that color and strictly smaller under the mixture. [Necessary.lean](../Lifting/Arbitrary/Necessary.lean) takes products of signs and bounds their correlation gap by the discrepancies of four rectangles.

## Why the graph criterion suffices

Sample a uniform row and, conditionally, two independent uniform columns, one of each color. The [pair law](../Lifting/Arbitrary/Channel.lean) is invariant under swapping. Two rows that share a minority-color neighbor also share a neighbor of the other color. The resulting common observation bounds their squared difference by a multiple of the conditional variance. [Gap.lean](../Lifting/Arbitrary/Gap.lean) propagates this bound along paths to obtain strict contraction.

The [shared channel](../Lifting/Balanced/Channel.lean) records the two conditional densities and their product in `PairChannel`. The `UniformPair` assumptions supply swap symmetry and uniform marginals. Balanced gadgets and biregular gadgets with unequal color frequencies can therefore use the same transfer proof.

[Pairing.lean](../Lifting/Arbitrary/Pairing.lean) combines this experiment with its transpose for signed and positive recovery. [SOSApply.lean](../Lifting/Arbitrary/SOSApply.lean) feeds the contracting channel into the general Gram smoothing proof. The [swap identity](../Lifting/Balanced/SOSFiber.lean#L122) transfers the approximation back to the correct conditional average.

## Checks and examples

- `balanced_criterion` specializes the graph test to real sign-matrix rank at least two. [BalancedCase.lean](../Lifting/Arbitrary/BalancedCase.lean) checks the equality of profiles and the unchanged recovery predicates. The original [balanced development](BALANCED.md) is included.
- `five_recovery` verifies all four conclusions for the gadget on $\mathbb Z/5$ with output zero exactly when $y-x\in\{0,1\}$. Its zero fiber has probability $2/5$.
- `and_fails` and `xor_fails` check the degree and connectivity obstructions, respectively.

## Reproduction

The project pins Lean 4.37.0-rc2 and mathlib commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`. From the repository root, with Elan installed, run

```sh
python3 scripts/cache.py
./Recovery/verify.sh
```

The script checks the recorded audits for [arbitrary gadgets](axiom-audit.txt), [balanced gadgets](balanced-audit.txt), [sparse recovery](sparse-audit.txt), [sampling](sampling-audit.txt), [the strengthenings](strengthening-audit.txt), [interactive quantum lifting](quantum-audit.txt) and the [analytic recovery revision](revision-audit.txt). [Replay.lean](Replay.lean) then rechecks the proofs in Lean's kernel, loading shared dependencies once. See the [recorded replay](kernel-replay.txt).

The quantum sampling model is described in [SAMPLING.md](SAMPLING.md). Search and field-valued recovery have separate statements.
