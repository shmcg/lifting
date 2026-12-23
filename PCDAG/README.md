# Constant-size lifting from polynomial calculus to rectangle DAGs

Lean 4.29.0 with mathlib v4.29.0, pinned at `8a178386ffc0f5fef0b77738bb5449d50efeea95`.

The main results are `PCAll.lifting`, `PCL.lifting` and `PCL.Walsh.exponential`. The last theorem proves the lower bound for a fixed family of binary span predicates with an arithmetic encoding of its input bits. The degree bound for Tseitin and the expansion estimate are proved inside the project.

## Checking the proofs

With elan, Git and Bash installed, run the following from this directory.

```bash
bash check.sh
```

The script resolves the pinned dependency, downloads the needed mathlib cache, runs `lake build`, and compares the dependency lists printed by `lake env lean Audit.lean` with the ones in `audit.txt`. Use `bash check.sh --cached` when the dependencies and their compiled artifacts are already available. The first build needs network access. The source archive omits downloaded packages, local path overrides, and build outputs.

For an extra kernel replay of each project module after the build, run `bash replay.sh`. It invokes Lean's own `leanchecker` one module at a time to keep memory use low. The root module contains imports only. The audited declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.

## Main statements

Let $n$ be the number of coordinates of a Boolean search relation $R$. A vertex of a rectangle DAG has one set on each side. The root is full. Either one answer works on a vertex, or two earlier rectangles cover it. They may overlap and extend beyond their parent. An Index input comprises selectors $x_i$ and tables $y_i$, and feeds $z_i=y_i(x_i)$ to $R$.

* **All degrees.** In [RectangleLower.lean](PCProof/RectangleLower.lean), `PCAll.lifting` fixes one Index alphabet for every input length and field. A size-$s$ rectangle DAG implies PC degree at most $256\lceil\log_2(2s)\rceil$. Its contrapositive `PCAll.rectangle_lower` turns degree greater than $256(d+1)$ into a size lower bound greater than $2^d$. See the [proof map](AllDegrees.md).
* **Choosing the exponent.** In [PCTradeoff.lean](PCProof/PCTradeoff.lean), `PCAll.tradeoff` gives a single Index alphabet of at most $2^{Ca}$ addresses for each positive integer $a$, with an absolute $C$. PC degree at least $d>0$ forces more than $2^{ad}$ vertices.
* **Linear degree.** In `PCProof/Lifting.lean`, `PCL.lifting` chooses $q>0$ and $n_0$ given any real $\alpha>0$, before the field, relation, or input length are chosen. For $n\ge n_0$, a DAG of size at most $2^n$ for the Index lift gives a polynomial calculus derivation of $1$ of degree at most $\lfloor\alpha n\rfloor$. The existence of the DAG suffices, so no separate totality assumption on $R$ is needed.
* **Syntactic degree.** `PCL.PolynomialCalculus` uses mathlib's `MvPolynomial`. The initial lines are literal products for subcubes having a common answer. Rules are zero, addition, scalar multiplication, and multiplication by one variable with the degree restriction. `PCL.PolynomialCalculus.degree` bounds every derived line. The formal derivation uses no Boolean axioms. `PCL.PC` is an intermediate system whose conclusions are indicators. `PCL.PC.toPolynomialCalculus` expands these proofs without increasing the degree.
* **Contrapositive.** `PCL.rectangle_lower` takes an integer $a>0$. For the resulting fixed $q$, if $n\ge 2a$ and there is no degree-$\lfloor n/a\rfloor$ refutation, every lifted rectangle DAG has more than $2^n$ vertices. This is the version used in the circuit argument.
* **Tseitin.** `PCL.tseitin_polynomial_calculus` proves the rational degree lower bound under a cut condition. `PCL.Walsh.degree_lower` instantiates it at $\lfloor n/1536\rfloor$ on explicit graphs with $n=8\cdot 4^m$ arc slots. `PCL.Walsh.dag_exponential` applies the contrapositive to this ordinary PC bound.
* **Circuits.** `PCL.MonoCircuit` uses one port for each input, then $s$ internal gates in topological order. Internal gates are constants or binary AND and OR gates. Fan-out is unrestricted. Boolean assignments use predicates with pointwise implication as their order. `PCL.MonoCircuit.rectangles` and `PCL.SpanGame.asPaddedDag` turn a correct circuit into a DAG of size $L+s$.

The final theorem `PCL.Walsh.exponential` in `PCProof/WalshLayout.lean` gives one $q>0$ for which `PCL.Walsh.language q L` is monotone at every length. Write $c=4q^{16}$. At every $L\ge(384+c)c$, every circuit computing this predicate has

$$s>2^{\lfloor L/c\rfloor}.$$

The exponent counts the entire padded input. `PCL.Walsh.native_exponential` treats the natural input index set. `PCL.Walsh.explicit_exponential` handles arbitrary injective placements into the padded length. The final theorem fixes the placement by numbering vertices and local address tuples.

## Which function is hard?

At length $L\ge q^{16}$ take $m=\lfloor\log_4\lfloor L/q^{16}\rfloor\rfloor$. Vertices are pairs of $m$-bit strings. The eight moves in `PotentialWalsh.lean` are four shifts added to the opposite string and four translations in the top two bits. There is one arc slot per move and vertex. Loops are ignored in the incidence sets. Keep both directions of nonloop arcs as distinct variables. Charge the origin one and all other vertices zero.

Each vertex has at most 16 incident arc slots. Each local assignment of addresses to its incident arcs labels one vector over $\mathbb F_2$. It has a target coordinate equal to the charge and a one at each selected arc-address coordinate. Its Hamming weight is at most 17 by `PCL.Walsh.row_weight`. The input enables a subset of these vectors. Accept if the unit target lies in their span. Unused bit positions have no effect. Lengths below $q^{16}$ give the constant false predicate.

Alice chooses consistent addresses, making the sum of her selected vectors equal the target. Bob chooses vectors orthogonal to the linear test given by his table and a one in the target coordinate. A port enabled by Alice and disabled by Bob witnesses a violated Tseitin equation. This uses $\mathbb F_2$ for the span predicate and $\mathbb Q$ for the proof lower bound.

## Linear-degree and circuit proofs

The proof follows the quantitative statement of *Constant-size lifting from polynomial calculus to rectangle DAGs*. The formalization uses the following arguments.

1. `Potential`, `Entropy`, `Cover`, and `Prune` establish the common restriction. A counting argument using random colorings supplies the exceptional rows and columns directly.
2. `Local`, `LocalPivot`, `BoxCount`, `Assemble`, and `Parameters` give the polynomial simulation. Linear independence of finite differences gives the selector bound. The proof budgets for every ordered pair of children.
3. `TseitinPC` proves the degree bound via signed moments. `DualExtension` extends vanishing by one test degree when a line has degree below the bound. This is the step that permits multiplication by a variable.
4. `PotentialGrowth`, `WalshTransform`, `PotentialExpander`, and `WalshCut` prove the expansion inequality for the binary graph, replacing the draft's cited Margulis–Gabber–Galil example. `WalshCircuit` and `WalshLayout` finish the bound.

The gadget used in the circuit argument depends on the chosen linear degree fraction. The separate all-degree theorem gives a uniform logarithmic bound for a single fixed gadget. The graph and input positions are explicit, and Gaussian elimination tests span membership in polynomial time. The running time of that algorithm has not been formalized.

Two further corollaries are included. `PCL.binary_span_exponential` uses an existence proof for bounded incidence systems. `PCL.Uniform.exponential` uses a second fixed predicate with the graph and charges encoded in its input. The primary theorem is `PCL.Walsh.exponential`.
