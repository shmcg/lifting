# Sum-of-squares lifting and Max 3-XOR

The main result is [balancedIndex_lower_bound](Balanced.lean#L46). A normalized linear functional with $\Lambda(p^2)\ge 0$ for $\deg p<k$ and $\Lambda(f)\le-\delta<0$ gives

$$
\operatorname{rank}_{\mathrm{psd}}(f\circ B_q^n)\,\lVert f\rVert_\infty
\ge 2^{k/2}\delta
$$

for nonnegative $f$ of degree at most $2(k-1)$, provided $k\ge 1$, $q$ is positive and even, and $qk\ge 32n$. The degree cutoff applies **before squaring**. If $k\ge\alpha n$ for fixed $\alpha>0$, any even $q\ge32/\alpha$ suffices. The [Max 3-XOR theorem](SDP.lean#L90) uses precisely this regime.

Import `Lifting.SoS` for the declarations in `Cslib.Communication.SoS`. The Lean statements quantify over all real PSD factorizations of dimension $r$ and use squared inequalities.

## The approximation behind the bound

Put $q=2m$. In [masked Index](Profile.lean#L29), Alice holds an address $j$ and a bit $b$, Bob holds a table $x\in\{0,1\}^m$, and the output is $b\oplus x_j$. This is a [restriction of balanced Index](Balanced.lean#L46) using the complementary pairs $(x_i,1-x_i)$.

For $n$ blocks, let $H(j,b,x)=\operatorname{tr}(P_{j,b} Q_x)$ with real $r\times r$ PSD factors and entries of $H$ bounded above by $M\ge 0$. Its average on the fiber of $z$ is

$$
\bar H(z)=\mathbb E_{j,x}H\big(j,z\oplus(x_{i,j_i})_{i=1}^n,x\big).
$$

For every $t\ge 1$, [maskedIndex_approximation](Lifting.lean#L53) produces a [sum of squares](Squares.lean#L31) $s=\sum_i p_i^2$ with $\deg p_i<k$ and

$$
\left(\sum_D\big|\widehat{\bar H-s}(D)\big|\right)^2
\le t^{-k}\left(1+\frac{t^2}{2m+1}\right)^n(rM)^2.
$$

Taking $t=4$ and $mk\ge16n$ makes the multiplier [at most $2^{-k}$](Lifting.lean#L44). Two consequences use different properties of this error.

- **Exact lifting.** For $H=f\circ g^n$ with $g$ the masked gadget, $\bar H=f$. Each character of degree at most $2(k-1)$ factors as $\chi_U\chi_V$ with $|U|,|V|<k$. Apply positivity to $(\chi_U\pm\chi_V)^2$ to bound its moment in absolute value by one. Thus $\delta\le\Lambda(s-f)\le\sum_D|\widehat{f-s}(D)|$. See [the moment argument](Positive.lean#L97) and [the exact bound](Lifting.lean#L80).
- **Entrywise approximation.** If $H$ is within $\xi$ of $f\circ g^n$ entrywise, $\bar H$ is within $\xi$ of $f$ uniformly. Fourier inversion bounds uniform error by the sum of absolute Fourier coefficients. When $\lVert f-s\rVert_\infty\ge\delta$ for every such $s$, $0\le\xi\le\delta$ and $0\le f\le M$, this gives $r(M+\xi)\ge 2^{k/2}(\delta-\xi)$. See [masked Index](Approx.lean#L51) and [balanced Index](Balanced.lean#L68).

## A Gram matrix for one coordinate

First [normalize the factors](Normalize.lean#L176) so their traces are at most $M$ and $r$, respectively. For $M>0$, add a small positive multiple of the identity to the set of column factors, chosen to preserve the row bounds. A determinant maximizer on the convex hull is invertible. Conjugate the column factors so that the maximizer becomes the identity and conjugate the row factors inversely. The derivative toward each column gives the column trace bound. Convexity gives the row bound. For $M=0$ take zero factors.

For one table $x$, set $A=\mathbb E Q_x$ and $B_j=\mathbb E(-1)^{x_j}Q_x$. Then $A\pm B_j$ are conditional averages. Write $\sqrt{A\pm B_j}=a\pm b$ with symmetric $a,b$ and put $w=(2m+1)^{1/4}$. The [local construction](Local.lean#L121) takes

$$
U=\begin{pmatrix}a\\ wb\end{pmatrix},\qquad W_j=UU^\top.
$$

Evaluating the block indices of $W_j$ on $(1,\pm 1/w)$ recovers $A\pm B_j$. The key inequality is

$$
\lVert W_j\rVert_F^2
=\operatorname{tr}\big((a^2+w^2 b^2)^2\big)
\le \lVert A\rVert_F^2+\frac{w^4-1}{2}\lVert B_j\rVert_F^2.
$$

Indeed, $A=a^2+b^2$ and $B_j=ab+ba$. Expanding the traces reduces the estimate to $2(w^2-1)\le w^4-1$ and

$$
\operatorname{tr}(abab)-\operatorname{tr}(b^4)
=\operatorname{tr}\big((a-b)b(a+b)b\big)\ge0.
$$

The last trace pairs two PSD matrices, $a-b$ and $b(a+b)b$. Since $(w^4-1)/2=m$, averaging over $j$ and using [Parseval](Split.lean#L82) gives $\mathbb E_j\lVert W_j\rVert_F^2\le\mathbb E_x\lVert Q_x\rVert_F^2$.

## Iteration and truncation

[Iterate the local construction](Tensor.lean#L111) with the remaining tables fixed. Each step doubles the matrix dimension and preserves the bound on expected squared Frobenius norm. The final matrix has blocks $(W_j)_{S,T}$ indexed by subsets of $[n]$. [Averaging against the mask](Profile.lean#L96) pairs each block with $\widehat P_j(S\triangle T)$ and multiplies it by $w^{-|S|-|T|}\chi_{S\triangle T}(z)$.

Keep the principal block $|S|,|T|<k$. For each fixed address and mask, it gives a [PSD quadratic form in low-degree characters](Squares.lean#L82). Factoring the form and averaging yields the desired sum of squares.

Every discarded pair has $|S|+|T|\ge k$. Cauchy–Schwarz gives a factor at most $r$ from the Gram matrices. In the other squared factor, the weight of a fixed Fourier coefficient $D$ is at most

$$
t^{-k}\sum_{S\triangle T=D}(t/w^2)^{|S|+|T|}
\le t^{-k}\sum_S(t/w^2)^{2|S|}
=t^{-k}(1+t^2/w^4)^n.
$$

The inequality follows because $S\mapsto S\triangle D$ permutes the subsets. [Parseval in the mask](Tail.lean#L85) and the row bound give the [Fourier error estimate](Error.lean#L119).

## Common SDPs for Max 3-XOR

A [common SDP](SDP.lean#L34) has a fixed affine slice of the real PSD cone and a feasible matrix for each assignment. Each nonempty instance has an affine objective equal to its satisfied fraction on those matrices. Throughout the slice the objective is bounded by the approximation factor times the instance optimum. Size is the matrix dimension.

Fix $0<\varepsilon<1$. The [gap construction](XORGap.lean#L129) gives an instance on $n=Bk$ variables with optimum at most $1/2+\varepsilon/8$ and pseudoexpectation one, where $B$ depends only on $\varepsilon$. It uses the [same moments](../Conical/XORLocal.lean#L144) as the LP proof. Boundary expansion partitions the low-degree moment matrix into rank-one PSD blocks.

Set $c=1-\varepsilon/4$. Since $(2-\varepsilon)(1/2+\varepsilon/8)\le c$, the slack $c-\mathrm{score}$ has gap $\varepsilon/4$ and is bounded above by one. [Give each variable $32B$ copies](Max3XOR.lean#L49), select one copy per variable for each row, and restrict the assignment columns to balanced tables. This realizes $B_{32B}$ and hence gives [exponential PSD rank](Max3XOR.lean#L112) with only a constant increase in the variable count.

Finally, [separation](Separation.lean#L106) approximates each valid slack on the assignment points by a PSD trace pairing plus a nonnegative constant. One extra coordinate absorbs the constant. [Closedness of bounded PSD rank](Closed.lean#L80) makes the factorization exact, even when the affine slice contains no positive definite matrix. Thus a dimension-$r$ relaxation [yields factors of dimension $r+1$](SDP.lean#L67). Padding unused variables and absorbing the extra coordinate gives [dimension at least $2^{\lfloor N/K\rfloor}$](SDP.lean#L90) for every sufficiently large $N$, with $K$ depending only on $\varepsilon$.
