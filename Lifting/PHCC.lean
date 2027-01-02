module

public import Lifting.PHCC.Quantitative
public import Lifting.PHCC.Parity
public import Lifting.PHCC.RankCriterion
public import Lifting.PHCC.SecondLevel
public import Lifting.PHCC.SharpSimulation

/-!
# Probabilistic degree lifting and the communication polynomial hierarchy

This module keeps the declaration names from the Lean companion to
*Probabilistic Degree Lifting and the Communication Polynomial Hierarchy*.

* `PHCC.intersection_classification` characterizes symmetric AND lifts in
  communication PH by polynomial-size AC⁰ circuits for the outer family.
* `PHCC.corollary_3` gives the second-level and maximum-influence criteria.
* `PHCC.intersection_lifting` and `PHCC.quantitative_lifting` give the
  probabilistic degree bounds for intersection and general gadgets.

The tensor price properties enter through the explicit hypothesis
`PHCC.Geometry p`. See `Lifting/PHCC/README.md` for the scope of the results
and `CheckPHCC.lean` for the companion's axiom checks.
-/
