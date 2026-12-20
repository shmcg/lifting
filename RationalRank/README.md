# Rational rank for AND functions

[RR.lean](RR.lean) contains the main statements and their proofs. It imports the detailed arguments in [RR/](RR/). The project uses Lean 4.37.0 and [CSLib-frontier at 195c8b9](https://github.com/cslib-community/cslib-frontier/tree/195c8b9417830039098423b49224717fbec8d4ad).

## What Lean proves

Let f be a Boolean function on the subsets of any finite type. Define R as the least integer such that two complex matrices of rank at most R satisfy

    M_c(X,Y) ≠ 0  ↔  f(X ∩ Y) = c      for each c ∈ {0,1}.

Write K = ⌈log₂(2R)⌉. The theorem `RR.rationalRankAND` proves that the deterministic AND decision tree depth is at most the smaller of

- 2¹¹⁷ (K + 1)²⁷
- 2²⁰⁷ (K + 1)²¹ (⌈log₂(K + 1)⌉ + 1)⁶

Both estimates are explicit natural-number inequalities. The constants were chosen for the proofs and are loose. The result includes constant functions. There is no symmetry assumption.

`RR.ofComplex` takes the two support matrices and a common rank upper bound directly. `RR.rank_spec` and `RR.rank_minimal` establish the minimum in the definition. `RR.ofQuotient` and `RR.ofRationalSparsity` handle exact Boolean quotients with a nowhere-zero denominator. They use the sum of the two ranks or monomial counts.

## Consequences

In this table D denotes the smaller bound above.

| Declaration | Conclusion |
| --- | --- |
| `RR.rankTree` | There exists a CSLib AND decision tree of depth at most D computing f. |
| `RR.rankIntervals` | At most 2ᴰ lower endpoints suffice. Every X has an endpoint T ⊆ X for which f is constant on [T,X]. |
| `RR.rankHeavyInterval` | For any probability mass function, one T works for a set of upper endpoints X of probability at least 2⁻ᴰ. |
| `RR.rankProtocol` | There exists a deterministic protocol for f(X ∩ Y) of depth at most 2D. |
| `RR.rankMonomials` | The real multilinear polynomial for f has at most 3ᴰ monomials. |

The formalization covers the single-copy rank bounds in [Rational rank and lifting for AND-functions](https://shmcg.github.io/papers/rational-rank-for-and-functions.pdf#page=14). The paper’s asymptotic support rank extension, product-distribution theorem and alternating-tree example lie outside this package.

## How to check

With Lean managed by elan, run the following from the repository root. This package has its own toolchain and dependency pins.

```sh
cd RationalRank
bash verify.sh
```

[verify.sh](verify.sh) runs the following checks and accepts only `propext`, `Classical.choice` and `Quot.sound` in the axiom lists.

```sh
lake build
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v RR
```

[Audit.lean](Audit.lean) prints the statements, definitions and axiom dependencies. `leanchecker` replays the project declarations against their imports with Lean's kernel. The [original verification record](verification.txt) includes the checksum of the source archive, the dependency revisions and the output of all 34 axiom checks and 26 module replays.

## Proof map

1. **Tree construction.** [Star](RR/Star.lean) and [Labels](RR/Labels.lean) formalize a maximum collection of disjoint changes with a common feasible upper endpoint. Choose a smallest passing row D. Intersect every test column with D. Now any other passing row above the known ones contains D. Triangularity bounds the label count, and maximality certifies the whole interval from D ∩ U to U.
2. **Both answers.** [Popular](RR/Popular.lean) implements the doubling argument with integers. [Detect](RR/Detect.lean) bounds the number of successful queries by a dimension. [Potential](RR/Potential.lean) uses minimum covers and an integer weight in place of explicit phases. [Simulate](RR/Simulate.lean) and [Tree](RR/Tree.lean) compile the counters by binary search. The resulting `RR.fieldSimulation` works over any field given packing and frequency bounds.
3. **Sensitivity.** [Load](RR/Load.lean) proves that if there are at most b disjoint changes at each input, every nonempty list of changes at one input has a coordinate occurring in at least a 1/(64(b+1)²) fraction of the list. Repetitions are allowed. [Fractional](RR/Fractional.lean) proves the equivalence to CSLib’s real-valued packing definition and the inequality FMBS(f) ≤ 64(MBS(f)+1)². The statement `RR.sensitivitySimulation` uses both CSLib measures directly.
4. **Recovery.** [Complex](RR/Complex.lean) uses a single real-linear projection preserving all nonzero entries at a cost of at most a factor two in rank. [Recover](RR/Recover.lean) obtains two real functions of degree at most 4K+8 with disjoint supports on the Boolean cube. One is nonzero at zero and the other at every singleton.
5. **Short finish.** [Separate](RR/Separate.lean) uses a Bernoulli average, an endpoint derivative bound and disjoint top-degree supports to prove m ≤ 2d⁴. [Pack](RR/Pack.lean) applies this to disjoint changes after identifying their coordinates.
6. **Sharper finish.** [Pulse](RR/Pulse.lean) constructs a bounded polynomial of degree at most 4√u by iterating x ↦ 4x(1−x). [Extension](RR/Extension.lean) handles multilinear substitution. [Overlap](RR/Overlap.lean) bounds a family of maximal Fourier supports of multiplicity u by 32d²u. [Shrink](RR/Shrink.lean) and [Sharp](RR/Sharp.lean) repeatedly remove a coordinate from the downward closure of those supports. This gives m ≤ 2¹²d³(⌈log₂(d+1)⌉+1).
7. **Assembly.** [Bounds](RR/Bounds.lean) and [SharpBound](RR/SharpBound.lean) prove the numerical estimates. [Intervals](RR/Intervals.lean) derives the leaf cover, averaging, protocol and sparsity consequences.

The proof uses CSLib-frontier's AND decision tree and communication models. The binary search in [Tree](RR/Tree.lean) adapts Sam McGuire's private lemmas from [AndSparsity.lean](https://github.com/cslib-community/cslib-frontier/blob/195c8b9417830039098423b49224717fbec8d4ad/CslibFrontier/Computability/DecisionTree/AndSparsity.lean). The rational-rank argument does not assume the KLMY conclusion. The source files credit the adaptations from CSLib-frontier. The upstream Apache 2.0 license and notices are included.
