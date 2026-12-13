# Lifting theorems in communication complexity

Lean 4 formalizations by Sam McGuire, built on [CSLib-frontier](https://github.com/cslib-community/cslib-frontier).

How much of a search problem's complexity survives when Alice and Bob compute each input bit with a fixed two-party gadget? With **balanced Index**, deterministic communication lower bounds transfer to protocols that compare arbitrary real numbers. With **16-bit inner product**, certificate lower bounds transfer even to overlapping rectangle covers of a single fiber.

[Real communication and degree](Lifting/Index/README.md) · [Conical lifting and LPs](Lifting/Conical/README.md) · [Circuit and proof complexity](Lifting/Monotone/README.md) · [Check the proofs](#check-the-proofs)

## Real communication and Nullstellensatz degree

Let $R$ be a search relation on $m$ bits. For each coordinate, Alice has an address $a\in[q]$ and Bob has a table $Y\subseteq[q]$. The bit is $\mathbf 1[a\in Y]$. Write $B_q$ for balanced tables of size $q/2$ and $I_q$ for unrestricted tables. Off the promise, every answer is allowed.

Write $D^{\mathrm{cc}}$ for deterministic bit complexity and $D_{\mathbb R}$ for the number of adaptive comparisons $u(x)<v(y)$ of arbitrary private real values, both in the worst case. For **every** promise relation,

$$
D^{\mathrm{cc}}(R\circ B_8^m)\le 50\,672\,D_{\mathbb R}(R\circ B_{16}^m).
$$

The [simulation](Lifting/Index/Balanced16.lean#L161) has no additive cost. Its [stronger form](Lifting/Index/Balanced16.lean#L101) chooses a fixed set of coordinates. The bit protocol's answer works for every promised completion of the bits on that set.

For a finite answer set and a field $\mathbb F$, let $d_{\mathbb F}(R)$ be the least $d$ admitting one multilinear polynomial $p_j$ of degree at most $d$ per answer, with

$$
\sum_j p_j(z)=1 \quad\text{for every }z\in\{0,1\}^m,\qquad p_j(z)=0 \quad\text{if }(z,j)\notin R.
$$

For [finding a falsified clause](Lifting/ProofComplexity/IndexLifting.lean#L98), this is Boolean-cube Nullstellensatz degree.

| Result | Lean proof |
| --- | --- |
| $d_{\mathbb F}(R)\le 608\,136\,D_{\mathbb R}(R\circ B_{16}^m)$ | [Balanced tables](Lifting/Index/SpacedRealDegree.lean#L74) · [Unrestricted tables of the same size](Lifting/Index/SpacedRealDegree.lean#L88) |
| $d_{\mathbb F}(R)\le 3072\,D_{\mathbb R}(R\circ I_{256}^m)$ | [Repetition and degree](Lifting/Index/RealDegree.lean#L75) |
| $D^{\mathrm{cc}}(R\circ I_{16}^m)\le 22\,768\,D_{\mathbb R}(R\circ I_{256}^m)$ | [All promises](Lifting/Index/PromiseSimulation.lean#L141) · [Factor 775 for subcube search](Lifting/Index/SubcubeSimulation.lean#L49) |
| Algebraic tilings of $R\circ I_{16}^m$ have total rank at least $2^{\lfloor d_{\mathbb F}(R)/4\rfloor}/6$ | [Rank bound over every field](Lifting/Index/ConstantIndex.lean#L48) |

A separate [weighted Möbius rectangle lemma](Lifting/Index/WeightedRectangle.lean#L109) controls the coefficients of a rectangle's conditional probability given the lookup word.

## Conical lifting and nondeterministic communication

Fix a word $b$ accepted by a predicate $P$. Suppose that forcing acceptance at $b$ requires fixing at least $d$ coordinates. Consider rectangles whose union covers every input pair with blockwise inner product $b$, and whose points all produce words accepted by $P$. With **sixteen bits per player per block**, [at least $2^d$ rectangles are necessary](Lifting/Conical/IP16.lean#L29).

For example, covering the all-zero fiber while avoiding words of Hamming weight $k$ takes [at least $2^{m-k+1}$ rectangles](Lifting/Conical/IP16.lean#L52) for $1\le k\le m$. Fixing just $m-k$ zeros leaves room for all $k$ ones.

The [conical decomposition](Lifting/Conical/Local.lean#L208) expresses the conditional mean of a nonnegative product as a nonnegative combination of subcubes. It also yields [nondeterministic bit lower bounds](Lifting/Conical/Nondeterministic.lean#L32), [fractional partition bounds](Lifting/Conical/Partition.lean#L120) and [approximate nonnegative rank bounds](Lifting/Conical/Rank.lean#L222).

## Applications

* **Max 3-XOR.** For each fixed $0<\varepsilon<1$, a [common LP relaxation](Lifting/Conical/XORRelaxation.lean#L36) achieving factor $2-\varepsilon$ requires [exponentially many inequalities](Lifting/Conical/Max3XOR.lean#L78) in the number $N$ of variables. At factor two, [$2\binom{N}{3}$ inequalities suffice](Lifting/Conical/XOREndpoint.lean#L45).
* **Monotone computation.** For every $n\ge 2^{70}$, [one monotone Boolean function](Lifting/Monotone/RealGenerationPadding.lean#L68) has a monotone Boolean circuit with at most $4n$ gates, yet needs $2^{\Omega(n/\log n)}$ monotone real formula leaves and $2^{\Omega(n/\log n)}$ monotone span program rows over every field. Its monotone real circuit depth is $\Omega(n/\log n)$.
* **Proof depth.** A family of [CNFs of width at most 27 with linear-length Resolution refutations](Lifting/Pebbling/PTCProofDepth.lean#L45) requires $\Omega(N/\log N)$ depth in [Stabbing Planes](Lifting/Pebbling/PTCProofDepth.lean#L114) and [binary semantic Cutting Planes](Lifting/Pebbling/PTCProofDepth.lean#L122), where $N$ counts variables.

The proof guides distinguish formalized lower bounds from accompanying arguments for optimality. The earlier [deterministic low-discrepancy lifting theorem](https://github.com/cslib-community/cslib-frontier/blob/3123f7a02a63349fd318529fc27a5f8fe12ca28d/CslibFrontier/Computability/Communication/Lifting/LogarithmicLifting.lean#L141) for growing alphabets is re-exported from CSLib-frontier.

## Check the proofs

From the repository root with [elan](https://github.com/leanprover/elan) and Python 3 installed, run

```sh
python3 scripts/cache.py
lake build --wfail --iofail
lake env lean Check.lean
```

The first command fetches the needed Mathlib cache files. It is optional. Lake uses the committed toolchain and dependency revisions. [Check.lean](Check.lean) lists the main theorems, prints their axiom dependencies and rejects local theorems that depend on axioms outside `propext`, `Classical.choice` and `Quot.sound`.

To replay each module’s declarations in the Lean kernel, run `LEAN_NUM_THREADS=1 lake env leanchecker Lifting`.

To explore the results in Lean, open a file in the project and follow a declaration to its definition.

```lean
import Lifting

#check Cslib.Communication.Lifting.exists_balanced16_protocol
#check Cslib.Communication.Lifting.Spaced.exists_partition_of_real_protocol
#check Cslib.Communication.Conical.certificate_lifting_ip16
#check Cslib.Communication.Conical.max3XOR_lp_lower_bound
```

For narrower imports use `Lifting.Index`, `Lifting.Conical` or `Lifting.Applications`. The project keeps the original declaration names so that theorem references carry over.

## Credits

See [NOTICE](NOTICE) for source revisions and attribution. OpenAI models assisted with the mathematics, exposition, Lean implementation and checks. Lean checks the formal statements. The correspondence to the intended mathematics remains open to review.

[Apache License 2.0](LICENSE)
