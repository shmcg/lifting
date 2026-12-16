# Bounded multiplicity in Arthur–Merlin communication

In the [usual uniform public-tape model](Uniform.lean), suppose that Merlin sends $c$ bits and each disjoint input has at most $k\ge 1$ accepting proofs for each tape. At error $1/3$ we prove

$$
n\le 10^{35}(c+1)^4 k^{10}.
$$

For example, at $k=2$ this still gives $c=\Omega(n^{1/4})$. At polylogarithmic cost it forces multiplicity at least $n^{1/10}/(\log n)^{O(1)}$ on some disjoint input and tape. The argument places no bound on the number of proofs for intersecting pairs.

## Statements

Import `Lifting.AM`. Inside the namespace `UAM.Bounded`, [Family](Family.lean) records a single tape's labelled rectangles and their multiplicity bound. [Protocol](Lower.lean) allows any finite distribution on tapes. It requires completeness on every disjoint pair and soundness only on pairs with one common coordinate.

| Theorem | Hypotheses |
| --- | --- |
| [`UAM.Bounded.lower_bound`](Main.lean) | Weighted tapes, completeness $2/3$, soundness $1/3$ |
| [`UAM.Bounded.perfect_lower_bound`](Main.lean) | Weighted tapes, completeness $1$, soundness $1/2$ |
| [`Cslib.Communication.Hierarchy.AM.disj_bounded_multiplicity`](Uniform.lean) | Uniform public tape and soundness on all intersecting inputs |
| [`Cslib.Communication.Hierarchy.AM.disj_private_unambiguous`](Private.lean) | Two independent uniform private tapes, one proof per disjoint input, completeness $1$, soundness $1/2$ |

The last result applies in particular when the proof distribution is independent of the disjoint input. This is the zero-information condition of [Göös, Pitassi and Watson](https://www.cs.toronto.edu/~toni/Papers/arthur-merlin.pdf). The Lean theorem works without this additional condition.

## Proof guide

1. **Start above the multiplicity bound.** Let $m$ be the smallest power of two greater than $k$. On a split $D$, Alice receives a uniform subset of $D$ and Bob a uniform subset of its complement. A candidate is an $m$-set of labels. It cannot be active on both sides, even for different inputs on this split. [Initialization](Initial.lean) uses this fact to orient all active candidates with high probability under noise.
2. **Halve the size.** For disjoint $r$-sets $S,J$ with $2r=m$, [evaluate the orientation](Graph.lean) of their union. The two players propose active $r$-sets or pass. [Two rectangle checks](Round.lean) verify whether the other player has an active label in either proposal. A failed check lets the protocol orient every candidate touching that proposal.
3. **Handle untouched candidates.** Each auxiliary split has exponential weights and a fixed [reserve](Weights.lean). Unless both players pass, the expected log of the total weight drops. On a double pass, the reserve and the [accumulated losses](State.lean) give a [new orientation](Stop.lean) that is correct in expectation with error at most $0.24$. [Reducing the noise by 512](Restore.lean) brings this error back to $0.01$.
4. **Control the full transcript.** The [sampler](Sampler.lean) bounds the squared changes of scores. The [composition lemma](Calculus.lean) controls triangular discrimination with arbitrary incoming transcript masses. This lets costs add over adaptive rounds. The [stage induction](Stage.lean) ends at singletons, where an accurate orientation precludes a common active label.
5. **Plant a collision.** The [fixed-tape comparison](Lower.lean) reuses the [transfer theorem](../UAM/Transfer.lean) for two players who disagree on the split at the planted coordinate. [Summing the costs](Budget.lean) gives the exponent $10$. Nine powers come from $512=2^9$, and one comes from the starting noise rate.

Run the [repository checks](../../../README.md#check-the-proofs). For kernel replay of this part after building, run `LEAN_NUM_THREADS=1 lake env leanchecker Lifting.AM.Bounded`.
