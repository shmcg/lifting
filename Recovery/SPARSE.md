# Sparse recovery proof guide

[`Arbitrary.Sparse.analytic_recovery`](../Lifting/Sparse.lean) states the main result with all constants and quantifiers visible. Import `Lifting.Sparse` to get the full development. All names below are in `Arbitrary.Sparse` unless a different namespace is given.

## The bounds

Let both color graphs of the finite surjective gadget be connected and biregular. This is the predicate [`Arbitrary.Combinatorial`](../Lifting/Arbitrary/Graph.lean). Each output word has a uniform conditional distribution on its fiber. The identity [`Arbitrary.profile_eq_fiber`](../Lifting/Arbitrary/Fiber.lean) relates this distribution to the function `profile` in the statements. Fourier coefficients always use uniform measure on the output cube, including for a biased gadget.

For real PSD factors with $\operatorname{tr}A_x\le u$ and $\operatorname{tr}B_y\le v$, set $L=uv$ and $f=\Phi_g[(x,y)\mapsto \operatorname{tr}(A_x B_y)]$. There are $C,c>0$ depending only on $g$. For every $d\ge 0$ one can choose $q=\sum_j p_j^2$ with each $\deg p_j\le d$ and

$$
\sum_S |\widehat{f-q}(S)|\le C e^{-cd} L,\qquad
\sum_j \left(\sum_S |\widehat p_j(S)|\right)^2\le C 9^d L.
$$

The Lean predicate `DegreeLT (d+1)` is the span of functions depending on at most $d$ coordinates. [`Budget`](../Lifting/Sparse/Basic.lean) carries a finite family with nonnegative weights. [`Budget.roots`](../Lifting/Sparse/Recovery.lean) absorbs their square roots to give the literal formula above, preserving both inequalities.

Two further conclusions use $m=1+\lceil 9^d e^{cd}\rceil$. Each root has degree at most $d$ and uses at most $m$ Walsh characters.

* Some such SOS approximates $f$ with Fourier error at most $2C e^{-cd}L$.
* The function $\Pi_{\le 2d}f + 2C e^{-cd}L$ is exactly such an SOS.

The three representations can use different roots. [`SparseSOS.roots`](../Lifting/Sparse/Joint.lean) turns the inductive cone into finite unweighted sums. [`TraceRecovery.rank`](../Lifting/Sparse/Recovery.lean) applies the earlier real PSD normalization so that one can substitute $rM$ for $L$ when the matrices have dimension $r$ and all entries of the factored table are at most $M$. The results include vanishing trace bounds and the empty cube.

## Proof dependencies

1. [Channel](../Lifting/Sparse/Channel.lean) combines paired columns and paired rows into one latent alphabet. Its two kernels both satisfy the pre-existing contracting-channel interface. [Fiber](../Lifting/Sparse/Fiber.lean) proves the single-letter identity tensorizes and the product mass is invariant under each coordinatewise swap.
2. [Smoothing](../Lifting/Sparse/Smoothing.lean) refines the final cut and transport steps. At the cut it carries forward the fourth-moment estimate from the old interpolation lemma. At transport it uses Jensen on the trace of the stacked Gram matrix. In [TwoSided](../Lifting/Sparse/TwoSided.lean), each frame $F$ has $\mathbb E\|F\|_F^4\le 8+K^2$ and squared Gram error at most $(K e^{-kd})^2$ for unit trace bounds. This keeps $K,k$ independent of matrix dimension.
3. [Transfer](../Lifting/Sparse/Transfer.lean) pairs equal Walsh frequencies and bounds the cost of replacing both factors. [Hyper](../Lifting/Sparse/Hyper.lean) proves the mixed fourth-moment estimate by induction on the cube. [Gram](../Lifting/Sparse/Gram.lean) regroups the scalar squares by Fourier mask and bounds the squared root norms.
4. [Average](../Lifting/Sparse/Average.lean) averages over a fresh uniform swap word for each latent word. Swap invariance recovers the original pairing. This also works for a biased gadget without choosing representatives of unordered pairs.
5. [ShiftMoment](../Lifting/Sparse/ShiftMoment.lean), [ShiftFourier](../Lifting/Sparse/ShiftFourier.lean) and [Shift](../Lifting/Sparse/Shift.lean) prove the finite moment identity, sparsification with shift $B/(m-1)$ and the cutoff correction using two characters per root. [Conclusion](../Lifting/Sparse/Conclusion.lean) gives the support size and error above. [Recovery](../Lifting/Sparse/Recovery.lean) combines the arguments and proves the graph criterion in both directions. The converse forgets sparsity and uses the existing SOS characterization.
6. [Examples](../Lifting/Sparse/Examples.lean) checks the four-bit selector $a\oplus b\oplus(i\land j)$ and the five-by-five gadget with one color of probability $2/5$. For balanced gadgets the criterion is equivalent to sign-matrix rank at least two.

## Joint support

[Mixture](../Lifting/Sparse/Mixture.lean) constructs a bounded convex mixture of sparse roots. [Empirical](../Lifting/Sparse/Empirical.lean) proves a finite averaging lemma by choosing terms successively to control the squared error. [Joint](../Lifting/Sparse/Joint.lean) combines them. For **any** probability law $\nu$ and root budget $B$, `joint_counts` gives an SOS supported on a single set of at most $km$ characters within $B/m + B/\sqrt k$ of $q$ in $L_1(\nu)$, for positive counts and $B>0$.

For $\delta>0$, `joint_compression` uses $m=\max(1,\lceil 2B/\delta\rceil)$ and $k=m^2$, with a separate zero-budget proof. Thus the union has size at most $m^3$. In `RootRecovery.joint` take $B=C9^dL$ and obtain total error at most $Ce^{-cd}L+\delta$. The individual-support statement above controls Fourier error. This common-support statement controls integrated absolute error.

## Replaying the proof

Follow [Reproduction](README.md#reproduction) in the recovery guide. [CheckSparse.lean](CheckSparse.lean) checks the public signatures and audits 33 results. [Replay.lean](Replay.lean) replays all project declarations together in the Lean kernel with external dependencies imported. All original mathematical modules are unchanged. The separate [quantum sampling extension](SAMPLING.md) applies these bounds to real factors constructed from a complex protocol.
