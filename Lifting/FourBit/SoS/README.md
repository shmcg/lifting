# Four-bit sum-of-squares lifting

Alice holds two signs. Bob selects one and optionally negates it. Write $G$ for this [four-bit gadget](../Gadget.lean). The proof uses one copy of $G$ per coordinate, including when the degree is sublinear in $n$.

For a function $f$ on the Boolean cube, let

$$
\Delta_d(f)=\inf_{\deg p_j<d}\left\lVert f-\sum_j p_j^2\right\rVert_\infty.
$$

The cutoff applies **before squaring**. Smoothing and four-bit recovery share the [strict degree predicate](../../Balanced/Smooth/Degree.lean) and [Gram decomposition](../../Balanced/SOS.lean). On words indexed by `Fin n`, `SOSLift.SOS` and `Balanced.Swap.SOS` are definitionally equal.

[Walsh.sos_iff](Walsh.lean) identifies the cone with finite sums of squares of elements of the span of Walsh characters of weight below $d$.

## Recovery and lifting

For any nonnegative matrix $M$ of real PSD rank $r$, let $\Phi M$ denote its uniform fiber average. [SOSLift.recovery_G4_fourier](Statement.lean) gives an SoS $q$ of root degree below $d$ with

$$
\left\lVert\widehat{\Phi M-q}\right\rVert_1
\le C r e^{-cd}\lVert M\rVert_\infty.
$$

[SOSLift.recovery_and_lifting_G4_linear](Statement.lean) gives $\Delta_d(\Phi M)\le C r e^{-cd}\lVert M\rVert_\infty$ and, with the same absolute constants $c,C>0$, for $f\ge 0$ and $0\le\xi<\Delta_d(f)$,

$$
\operatorname{rank}^{\xi}_{\mathrm{psd}}(f\circ G^n)
\ge \frac{\Delta_d(f)-\xi}{C(\lVert f\rVert_\infty+\xi)} e^{cd}.
$$

Here approximate PSD rank is the smallest dimension of real PSD factors whose trace products approximate every entry within $\xi$. For $0\le f\le1$ and a gap of at least $\eta>0$, [fixed_gap_G4](Statement.lean) uses the lower bound $\eta e^{cd}/(2C)$. The [balanced Index theorem](../../SoS/README.md) also treats a pseudoexpectation gap under a separate condition on gadget size.

## Why the rank enters only once

1. [Selector.lean](../Selector.lean) checks row and column balance. [Fiber.lean](Fiber.lean) exhibits a nonzero minor. The balanced sign convention assigns $-1$ to true. Applying it to both the gadget and the output word gives exactly the original fiber average.
2. [Main.lean](Main.lean) applies [Balanced.exists_sos_iff_rank](../../Balanced/SOSMain.lean). The [general transfer](../../Balanced/SOS.lean) uses trace normalization and a mean-square Gram estimate. Together they cost one factor of $r$. Fourier inversion gives the uniform error bound because each character has absolute value one.
3. If $M$ approximates the lift entrywise to error $\xi$, averaging on each fiber gives $\lVert\Phi M-f\rVert_\infty\le\xi$ and $\lVert M\rVert_\infty\le\lVert f\rVert_\infty+\xi$. The triangle inequality and rearrangement yield the rank bound.

The earlier statements `recovery_and_lifting_G4`, `fiber_G4` and `lifting_G4` follow from $r\le r^2$ for integral rank, including zero. [Smoothing.lean](Smoothing.lean) separately recovers the original operator norm theorem from [general channel smoothing](../../Balanced/SOSEnd.lean).

## Check the statements

Run `lake build --wfail --iofail Lifting.FourBit.SoS.Statement` from the repository root. The [root audit](../../../Check.lean) checks these results. To inspect them individually, use

```lean
import Lifting.FourBit.SoS.Statement

#check SOSLift.recovery_G4_fourier
#check SOSLift.recovery_and_lifting_G4_linear
#check SOSLift.fixed_gap_G4
#print axioms SOSLift.recovery_and_lifting_G4_linear
```
