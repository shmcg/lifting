# Unambiguous AM communication for disjointness

Import `Lifting.AM` for [`Cslib.Communication.Hierarchy.AM.disj_unambiguous`](Uniform.lean)
in the repository's uniform public-tape model. Import `Lifting.AM.UAM` for
[`UAM.rectangle_lower_bound`](../UAM.lean) with arbitrary finite tape distributions
and the unique-intersection promise.

## The statement

The players hold two bit vectors of length $n$. The public tape $r$ has
an arbitrary finite distribution with nonnegative real weights summing to
one. For each tape, choose a finite family of at most $2^c$ rectangles
$A_{r,i} \times B_{r,i}$. The tape accepts exactly when a rectangle
contains the input.

* Every disjoint pair lies in at most one rectangle on each tape.
* Every disjoint pair is accepted with probability at least $2/3$.
* Every pair intersecting in exactly one coordinate is accepted with probability at most $1/3$.

There is no restriction on how many rectangles contain an intersecting
input. Pairs with at least two intersections have no soundness condition.

For $n \ge 4$, the conclusion is

$$
c \ge \frac{n^{1/4}}{2{,}000{,}000}.
$$

The uniform-tape corollary uses the repository’s [definitions of `prob` and `disj`](../Basic.lean).
It restricts soundness on all intersecting inputs to the promise above.

| Lean declaration | Use |
| --- | --- |
| `UAM.rectangle_lower_bound` | Arbitrary rectangle families with a separate finite label type for each tape |
| `UAM.lower_bound` | $n \le 10^{21}(c+1)^4$ for all $n,c$, using the bundled protocol |
| `UAM.uam_disjointness` | Direct bound on $c$ for $n \ge 4$ |
| `UAM.cover_bound` | Distributional estimate for a single deterministic cover |

The bundled definition in [Problem.lean](Problem.lean) uses a fixed
alphabet of $2^c$ labels. [Rectangles.lean](Rectangles.lean) embeds
each tape's labels into this alphabet and proves that empty padding
preserves both acceptance and unambiguity.

## Checking the proof

Follow the [repository build instructions](../../../README.md#check-the-proofs).
For just this result, run the following commands from the repository root
after fetching the dependencies.

```sh
lake build Lifting.AM.UAM.Uniform
LEAN_NUM_THREADS=1 lake env leanchecker Lifting.AM.UAM
```

The [repository axiom audit](../../../Check.lean) includes these theorems.

## Proof map

1. **Noisy split graphs.** Fix a tape. The vertices are its labels.
   A pair is adjacent at a split if some Alice input supported on her
   side activates both. Uniqueness on disjoint inputs rules out two
   corresponding Bob activations on the complementary side.
   [Reliability.lean](Reliability.lean) proves that for each split,
   the smoothed graph separates the two kinds of active pairs except
   with probability at most $1/1000$ over the random inputs.
2. **Search.** Each of $20(c+1)$ rounds records one proposal per player.
   At every auxiliary split, a candidate receives the product of two
   factors $g(u)=((1+u)/2)^2$, applied to adjacency to Alice's proposal
   and nonadjacency to Bob's. In [Potential.lean](Potential.lean),
   every safe round that misses a fixed common label decreases the
   expected log ratio of total weight to its weight by at least $1/10$.
   [Complete.lean](Complete.lean) gives conditional success at least
   $99/100$. [SearchLaw.lean](SearchLaw.lean) proves that acceptance
   certifies a real common label even when the players use different splits.
3. **Why the exponent is four.** For a fixed history the score as a
   function of the auxiliary split is bounded in $[0,1]$.
   [Noise.lean](Noise.lean) bounds the sum of squared changes of its
   smoothed value by $1/(\tau(1-\tau))$ for
   $\tau=1/(10000(c+1))$. The squared sampling scale costs another
   $O((c+1)^2)$. [Kernel.lean](Kernel.lean) gives a cubic bound per
   round. [Tree.lean](Tree.lean) adds these bounds along adaptive
   histories, giving a quartic bound across all rounds.
4. **Planting one intersection.** [Info.lean](Info.lean) bounds the
   sum of changes from varying one input bit of a finite channel.
   [Stability.lean](Stability.lean) controls the cost of reassigning
   the split at a zero coordinate. [Transfer.lean](Transfer.lean)
   uses the product factorization of transcript probabilities to compare
   a disjoint pair with a pair having a single common coordinate.
5. **Finish.** [Bound.lean](Bound.lean) proves the estimate for one
   tape. [UAM.lean](../UAM.lean) averages over tapes and uses the two
   pointwise guarantees. [Positive.lean](Positive.lean) separately
   rules out $c=0$ for $n \ge 4$ using four singleton/complement pairs.
