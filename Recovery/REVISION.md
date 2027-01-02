# Analytic recovery and degree-to-rank lifting

The [Lean entry point](../Lifting/Revision.lean) imports the results below from the [January 2, 2027 paper](https://shmcg.github.io/papers/recovery-theorems.pdf). The [recorded audit](revision-audit.txt) includes the statements, the definitions of the optimization problems and the axiom checks. The earlier threshold and odd-clique dependencies in `Lifting/Analytic` come from the [version cited in the paper](https://github.com/shmcg/lifting/tree/369cc59e0c4679f76d0ae250454498c79cdb31d2/Recovery) with the old `Recovery/` source prefix removed.

| Paper | Lean declaration | Verified conclusion |
| --- | --- | --- |
| Theorem 5.7 | [`BaseLimit.sharp_exponent_one`](../Lifting/Revision/HCEndpoint.lean) | Finite rectangle prefactor, unit product prefactor and unit cost on every finite nonnegative factorization all have the same strict threshold. |
| Proposition 7.11 | [`PartitionGap.separations`](../Lifting/Revision/Partition.lean) | For arbitrarily large lengths the two total relations have at most $2n$ answers each. One error increment works for both gaps and all $k\ge5$. |
| Theorem 8.6(i) | [`CliquePSD.common_square` and `CliquePSD.common_even_exact`](../Lifting/Revision/CliqueEven.lean) | Order $3n+1$ suffices at additive error $1/4$ for odd $n$ and at zero error for even $n$. For every positive even $n$ this order is optimal. |
| Corollary 8.7 | [`CliquePSD.rankUp_attained`](../Lifting/Revision/CliqueBounds.lean) and [`CliquePSD.rankUp_curve`](../Lifting/Revision/RootUpper.lean) | The minimum over entrywise upward perturbations exists, and $\log(1+R_n^\uparrow(\eta))=\Theta(\log n+n\sqrt\eta)$ uniformly for odd $n\ge3$ and $0\le\eta\le1$. |

## Proofs

**Positive recovery.** For a finite surjective Boolean gadget with connected biregular color graphs and $1\le p\le2$, the condition is $p>p_{\rm HC}$. For the selector the threshold is $1+1/\sqrt2$. The [mixed Fourier estimates](../Lifting/Revision/Mixed.lean) use the less frequent color to keep both multipliers bounded. For unit $L^p$ inputs, write $D$ for the sum of their two mean deficits. The [positive expansion](../Lifting/Revision/HCActive.lean) costs at most $1+KD$ at a fixed base above one. The [interpolation step](../Lifting/Revision/HCExact.lean) combines that estimate with a pointwise bound $1-tD$ to give cost one at a slightly smaller base.

**Partition bounds.** [Query partitions](../Lifting/Revision/PartitionQuery.lean) charge weight times $2^{\rm width}$. [Communication partitions](../Lifting/Revision/PartitionComm.lean) charge rectangle weight. Both have exact normalization and pointwise error constraints. The proof keeps the zero column of the binary simplex construction, so $n=9d$ in Lean. Put $\delta=1/(48\cdot4^d)$. With $G_k$ the XOR of $k$ selectors, the proved inequalities are

$$
\begin{aligned}
\operatorname{prt}^{cc}_{1/3}(\mathcal R\circ G_1^n)&\le4,
&\operatorname{prt}^{dt}_{1/3+\delta}(\mathcal R)&\ge2^d/48,\\
\operatorname{prt}^{dt}_{1/3}(\mathcal S)&<2,
&\operatorname{prt}^{cc}_{1/3+\delta}(\mathcal S\circ G_k^n)&\ge(5/4)^d/48\quad(k\ge5).
\end{aligned}
$$

**Clique slacks.** The [common SDP](../Lifting/Revision/CliqueForm.lean) allows auxiliary variables and free affine equations. For even $n$, a balanced cut and single-vertex flips give a triangular submatrix with $3n+1$ nonzero diagonal entries. For odd $n$, the rank problem ranges over all clique choices and all cuts. The [lower bound](../Lifting/Revision/CliqueLower.lean) uses a signed interpolation formula on attainable layers, positivity at the middle layer and the existing selector recovery theorem. At $\eta=1/n^2$ the definition reduces to the [previously proved separation](../Lifting/Analytic/SlackSeparation.lean) between independent perturbations and a common shift.

The upper bound uses **one polynomial square**. For $1/n^2\le\eta\le1/4096$, choose $8n\sqrt\eta\le2^k\le16n\sqrt\eta$ and set $x=s/n$ where $s$ is the sum of the signs. Starting from $F_0=1$, use

$$
F_{j+1}=F_j(1-4^j x^2 F_j),\qquad
xD_j=1-F_j,\qquad
P(s)=s-\frac{D_{k+1}(x)}{4n}.
$$

The [recurrence](../Lifting/Revision/RootDefs.lean) defines $D_j$ polynomially, including at zero. The [margin estimate](../Lifting/Revision/RootApprox.lean) gives $s^2-1/2\le P(s)^2\le s^2-4\eta$ on the odd grid. The [degree and Fourier norm bounds](../Lifting/Revision/RootFourier.lean) allow [uniform sampling](../Lifting/Revision/RootSample.lean) to precision $1/(8n^3)$. The sampled square lies between $s^2-1$ and $s^2-\eta$. [Lifting each sampled character](../Lifting/Revision/CliqueLift.lean) and scaling the square by $1/4$ give the required full matrix. The [two endpoint estimates](../Lifting/Revision/CliqueBounds.lean) cover the rest of the interval.

## Reproduction

Use the Lean toolchain and dependency manifest at the repository root. Run the focused checks there with

```sh
lake build --wfail --iofail Lifting.Revision
lake env lean -DwarningAsError=true Recovery/CheckRevision.lean
```

For the combined library, run `lake build --wfail --iofail` and `lake env lean Check.lean`. The [verification script](verify.sh) compares the saved statements and axiom reports and runs a separate Lean kernel replay. The revision audit rejects any dependency outside `propext`, `Classical.choice` and `Quot.sound`.

Proposition 7.11 covers the two separation examples. The general partition bound lifting theorem (Theorem 7.9) and the lower bounds for common SDPs on odd cliques are outside this audit. The [earlier proof guide](https://github.com/shmcg/lifting/blob/369cc59e0c4679f76d0ae250454498c79cdb31d2/Recovery/ANALYTIC.md) covers pointwise information cost and the transcript sampler.
