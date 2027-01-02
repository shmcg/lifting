# Symmetric AND lifts and probabilistic degree

Let $f_n(z)=F_n(|z|)$ and $M_n(x,y)=F_n(|x\wedge y|)$. If $f_n$ has polynomial-size constant-depth circuits, substituting $x_i\wedge y_i$ for each input bit gives a rectangle circuit for $M_n$ of the same depth and width. This [direction](Circuits.lean#L291) is unconditional.

For the converse, the proof assumes [tensor prices](Geometry.lean#L199-L203) in characteristics two and three. Under these hypotheses, $M$ belongs to $\mathrm{PH}^{\mathrm{cc}}$ exactly when $F_n$ is constant outside two polylogarithmic tails, for all sufficiently large $n$. This gives both the ordinary circuit characterization and second-level protocols for $M$ and its complement.

## Imports

Use `import Lifting.PHCC` for the [whole development](../PHCC.lean), or import a module below on its own. All declarations are in the `PHCC` namespace.

| Import | Where to start |
| --- | --- |
| `Lifting.PHCC.Circuits` | [Gadgets, rectangle circuits, query circuits and AND substitution](Circuits.lean) |
| `Lifting.PHCC.Central` | [Central constancy and the separation from communication PSPACE](Central.lean#L235) |
| `Lifting.PHCC.Classification` | [The circuit and Walsh criteria for AND lifts](Classification.lean#L89) |
| `Lifting.PHCC.SecondLevel` | [Second-level equivalence](SecondLevel.lean#L235) and [maximum influence](SecondLevel.lean#L281) |
| `Lifting.PHCC.RankCriterion` | [Probabilistic rank, degree and modular circuits at one prime](RankCriterion.lean#L46) |
| `Lifting.PHCC.Quantitative` | [Variable error for general gadgets](Quantitative.lean#L173) and [intersection at error one third](Quantitative.lean#L230) |

## How the proofs fit together

1. **Recover a central period.** [Simulation](Simulation.lean) approximates rectangle circuits by low-rank matrices. The [window lemma](Windows.lean#L280) gives either a geometric progression in the span of translates or a prime-power period in the center. [Recovery](Recovery.lean#L155) uses rigidity to rule out the geometric progression. For AND, [combining the periods](Lower.lean#L114) from characteristics two and three gives period one.
2. **Build circuits from the profile.** Both models use [the same base-$p$ digit identities](ModCount.lean) and [the same test for agreement of two weights](Synthesis.lean). The residue determines the value in the center. Threshold tests distinguish individual weights in either tail. [Polynomial](Polynomial.lean) and [Query](Query.lean) give polynomial-size constructions. [Threshold](Threshold.lean) supplies the nonadaptive queries for the [second-level protocols](SecondLevel.lean#L214).
3. **Keep track of rank and error.** At a single prime $p$, [quantitative period recovery](Period.lean#L433) assumes `Geometry p`. [Degree synthesis](TailDegree.lean#L467) constructs probabilistic polynomials from the period. [Measures](Measures.lean) relates finite witnesses to the numerical rank and degree. For $0<\varepsilon\le 1/3$, the [general bound](Quantitative.lean#L173) uses separate even and odd weight profiles for XOR gadgets. For AND it uses ordinary probabilistic degree.

See the [theorem index](../../THEOREMS.md#symmetric-and-lifts) for the statements and [CheckPHCC.lean](../../CheckPHCC.lean) for the import and axiom checks.
