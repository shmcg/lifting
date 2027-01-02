# Threshold degree to sign rank on four bits

Alice holds two signs. Bob chooses one and optionally negates it. Write $G$ for this [four-bit selector](../Gadget.lean). The sign rank of a partial sign matrix is the minimum rank of a real matrix with the prescribed strict signs. Entries outside the promise are unrestricted.

Let $f$ prescribe a sign on each of some Hamming layers of the Boolean cube. If the signs alternate on $d+1$ layers in increasing order, [FourBit.Signed.thresholdRank](Threshold.lean) gives

$$
\operatorname{signrank}(f\circ G^n)\ge 2^{\lfloor d/9\rfloor}.
$$

The selected weights can have arbitrary gaps. Lean represents the layer profile by a function from natural numbers to real numbers, with zero for unspecified layers. It counts true coordinates as the Hamming weight. The hypothesis [alternates](Knots.lean) counts changes among the selected layers, independently of any missing layers between them.

[FourBit.Signed.thresholdDegreeRank](ThresholdDegree.lean) gives the same conclusion for threshold degree at least $d$ on a nonempty symmetric promise. The [polynomial argument](ThresholdDegree.lean) scans the prescribed weights in order. At a sign change at weight $t$, multiplying by $t-1/2-\sum_i z_i$ flips the sign on the current and subsequent layers and preserves all earlier signs. This constructs a polynomial of degree at most the number of sign changes, so a degree lower bound forces at least that many changes.

## Why nine coordinates?

1. **Find a short interval.** Set $m=\lfloor n/9\rfloor$. Partition the possible weights into at most nine consecutive intervals, each containing at most $m+1$ weights. One contains at least $1+\lfloor d/9\rfloor$ selected layers. [Extend that interval](Knots.lean) to $[a,a+m]$ inside $[0,n]$.
2. **Restrict the matrix.** [Each block of nine coordinates](Simulation.lean) implements one [nine-address selector](Selector.lean). Alice stores a constant sign and one data bit in each coordinate. Bob selects one data bit and sets the remaining outputs. The inactive and padding coordinates contribute exactly $a$ to the weight, so a virtual input of weight $w$ lands on layer $a+w$. Restricting rows and columns cannot increase rank.
3. **Recover two moments.** [Normalization](Signed.lean#L421) preserves all required strict signs. A row of the transposed selector reads one singleton Fourier coefficient, up to sign. Averaging its square over the nine addresses divides the sum of those squares by nine. Multiplying the transform by three cancels this factor. [Parseval](Nine.lean#L54) bounds the sum together with the squared mean, so the [common two-moment theorem](Signed.lean#L480) applies with gain $3$. From a rank-$r$ realization of the shifted profile $F(w)=f(a+w)$, the theorem recovers functions $P,Q$ on the $m$-cube satisfying

$$
\sum_S 3^{\lvert S\rvert}\lvert\widehat P(S)\rvert\le 1,\qquad
\sum_S 3^{\lvert S\rvert}\lvert\widehat Q(S)\rvert\le 1,\qquad
r\,\mathbb E Q\ge 1.
$$

Moreover $Q\ge 0$ everywhere and $Q(z)\le F(\lvert z\rvert)P(z)$ at every prescribed weight. The expectations and Fourier coefficients use the uniform measure.

## Interpolation on the layers

For $k+1$ alternating weights, [interpolation](Interpolate.lean) yields $2^k\mathbb E Q\le 1$. Together with the lower bound on the mean this gives $r\ge 2^k$.

- [Layer averages](Layers.lean) double-count edges between adjacent layers. Iterating the resulting identity bounds finite differences of character averages.
- [Divided differences](Difference.lean) reduce an arbitrary knot set to consecutive knots. The [character estimate](CharacterBound.lean) then combines the finite difference bound with the Fourier weights.
- [Lagrange interpolation](Lagrange.lean) expresses the error by one further divided difference. For the Hamming weight $W$ of a uniformly random word and any set $T$ of $j$ distinct weights, [the distance estimate](Distances.lean) gives $\mathbb E\prod_{t\in T}\lvert W-t\rvert\le m^{\underline j}/2^j$, using the falling factorial. This bounds both the interpolation weights and the mean remainder.

## Signed recovery for both selectors

Both proofs apply [balanced recovery for entrywise powers](../../Balanced/Signed.lean#L288) to [one normalized realization](Signed.lean#L440). The [variance bound](Signed.lean#L85) gives gain $\sqrt{2}$ for the four-bit selector. The [nine-address proof](Nine.lean#L98) pads each alphabet with an unused copy of the other. This makes the matrix square without increasing the factorization dimension.

Signed recovery assigns sign $+1$ to true, while the balanced gadget API assigns $-1$. For a mask with support $S$, [switching conventions](Signed.lean#L64) multiplies both the character and its Fourier coefficient by $(-1)^{|S|}$. This preserves [weighted Fourier mass](Signed.lean#L77) and [Fourier inversion](TwoTests.lean#L26).

For the four-bit selector, [matrix recovery](SignedRank.lean#L39) implies that [parity on $k$ coordinates](SignedRank.lean#L50) has sign rank at least $2^{k/2}$. For general promises, [twoTestRank](TwoTests.lean) gives a lower bound from the Fourier biases of a nonnegative measure on the promise and a signed measure of total mass one dominated by it.

## Verification

Run `lake build --wfail --iofail Lifting.FourBit.Signed.ThresholdDegree` from the repository root. To inspect the theorem and its dependencies, use

```lean
import Lifting.FourBit.Signed.ThresholdDegree

#check FourBit.Signed.thresholdDegreeRank
#print axioms FourBit.Signed.matrixRecovery
#print axioms FourBit.Signed.twoTestRank
#print axioms FourBit.Signed.ninePair
#print axioms FourBit.Signed.thresholdDegreeRank
```
