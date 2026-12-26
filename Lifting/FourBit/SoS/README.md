# Four-bit sum-of-squares lifting

Alice holds two signs. Bob selects one and optionally negates it. Write $G$ for this [four-bit gadget](../Gadget.lean) and $G^n$ for its coordinatewise product. This theorem uses one copy per coordinate, including when the degree is sublinear in $n$.

For a nonnegative function $f$ on the Boolean cube, let

$$
\Delta_d(f)=\inf_{\deg p_j<d}\left\lVert f-\sum_j p_j^2\right\rVert_\infty.
$$

The degree cutoff applies **before squaring**. [Walsh.sos_iff](Walsh.lean) identifies the cone used in Lean with sums of squares of elements of the span of Walsh characters of weight below $d$.

## Lower bound

[SOSLift.recovery_and_lifting_G4](Statement.lean) gives absolute constants $c,C>0$ such that for $0\le\xi<\Delta_d(f)$,

$$
\operatorname{rank}^{\xi}_{\mathrm{psd}}(f\circ G^n)
\ge e^{cd/2}\sqrt{\frac{\Delta_d(f)-\xi}{C(\lVert f\rVert_\infty+\xi)}}.
$$

Here the rank is the smallest dimension of real positive semidefinite factors whose trace products approximate every entry within $\xi$. [SOSLift.fixed_gap_G4](Statement.lean) specializes the bound to $0\le f\le1$. For each fixed gap $\Delta_d(f)-\xi\ge\eta>0$, it gives $a_\eta e^{c'd}$ with $c'>0$ independent of $\eta,n,d$.

This result uses a uniform distance gap. The [balanced Index theorem](../../SoS/README.md) also treats a pseudoexpectation gap under a separate condition on the gadget size.

## Recovery

For any nonnegative matrix $M$ of real PSD rank $r$, write $\Phi M$ for its [uniform average on each fiber](Fiber.lean). The same theorem proves

$$
\Delta_d(\Phi M)\le C r^2 e^{-cd}\lVert M\rVert_\infty.
$$

1. [Normalize the factors](Normalize.lean) so that the first family lies between zero and the identity and the traces of the second family are at most $r\lVert M\rVert_\infty$.
2. The [one-coordinate variance estimate](Unconditional.lean) controls the [degree tail](FinalDegree.lean) of a product channel. The [starting approximation](Start.lean), [polar correction](Polar.lean) and [iteration](Corrected.lean) yield [matrix smoothing](Main.lean) with constants independent of $n$.
3. After [projection](Projection.lean), averaging over mask flips converts the matrix error to a pointwise scalar error. [Recovery](Recovery.lean) expresses the trace of the resulting Gram matrix against each PSD factor as a sum of low-degree squares.

## Check the statements

From the repository root, run `lake build --wfail --iofail Lifting.FourBit.SoS.Statement`. To inspect the statements and their axiom dependencies, use a Lean file containing

```lean
import Lifting.FourBit.SoS.Statement

#check SOSLift.recovery_and_lifting_G4
#check SOSLift.fixed_gap_G4
#print axioms SOSLift.Walsh.sos_iff
#print axioms SOSLift.recovery_and_lifting_G4
#print axioms SOSLift.fixed_gap_G4
```
