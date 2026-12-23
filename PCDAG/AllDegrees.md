# Lifting polynomial calculus degree to rectangle DAG size

`PCAll.all_degrees` in [AllDegrees.lean](PCProof/AllDegrees.lean) proves
Theorem 1 of *Constant-size lifting for polynomial calculus degree*. Set
$m = 32768$ and $k = 2m 2^m$. For any finite set of input coordinates, any
search relation $R$, and any field $K$, a size-$s$ rectangle DAG for the
coordinatewise Index lift gives

$$
\mathrm{PC}_K(R) \le 256\lceil\log_2(2s)\rceil.
$$

The theorem takes the DAG itself. Its conclusion is a derivation of 1 in
`PCL.PolynomialCalculus`, using the literal products of valid subcubes,
linear combinations and multiplication by a single variable. No Boolean
reduction rule is used. There is no hypothesis on degree relative to the
number of input bits. The parameter $m$ stays symbolic with an equality
hypothesis to keep Lean from evaluating the large alphabet during elaboration.

## Proof map

All names below are relative to `PCAll`.

| Step | Lean entry points | Role |
| --- | --- | --- |
| Projection | `projection_moment`, `badMass_le` | Bound the cost of narrow certificates after independently exposing cells. |
| Two-sided entropy bound | `Cell.contract_forward`, `Cell.contract_reverse`, `Channel.tensor`, `Markov.contraction` | Prove one-cell contraction, pass to finite products, and recover the edge measure through a common intermediate word. |
| Weighted removal | `Removal.removal_of_bridges`, `Erase.small_cover` | Convert the entropy and projection estimates into two exceptional vertex sets. At reveal probability 1/4096 the projection estimate permits a moment parameter of 2000. |
| Pruning | `Pruning.valid_off_exceptions`, `Pruning.exception_mass` | Obtain one exceptional set for all root and child requests on a side. |
| Span recovery | `supported_witness`, `average_dimension`, `layer_mass`, `cover_with_holes` | Separate a failed span and bound its probability using dimensions on Hamming balls and the mass of the holes. |
| Sampling | `Sampling.sampler`, `Coupling.perRequest` | Make ownership fair at 32768 addresses, control the read addresses and couple complementary owners. |
| Assembly | `one_side`, `pc_of_per_request`, `all_degrees` | Satisfy all requests at once and derive the syntactic PC conclusion using the crossed gadget inside Index. |

The fixed-alphabet theorem is independent of the earlier linear-degree
argument in `PCL.lifting`.

## Choosing the constant in the exponent

In [PCTradeoff.lean](PCProof/PCTradeoff.lean), `PCAll.tradeoff` gives an
absolute $C$ such that for every positive integer $a$ there is an Index
alphabet $q$ with $0<q\le 2^{Ca}$. For every field and every $d>0$, if
there is no degree-$(d-1)$ derivation of 1, then every rectangle DAG for
this lift has more than $2^{ad}$ vertices. Rounding $a$ up covers real
exponents at least one. Alice can send one selector in at most $Ca$ bits.

The proof of this tradeoff takes a different route from the last page of
the draft. It keeps the first gadget fixed and groups $3b$ selectors,
with $b=768a$. Bob's grouped table stores the threshold at $b$ of the
chosen bits. Pulling the DAG back gives a cube derivation at degree
$D=256\lceil\log_2(2s)\rceil$ on the expanded coordinates.

* `Block.weights` chooses signed weights on each of the two threshold
  fibers. They agree on every face fixing fewer than $b$ bits. Alternating
  signs on a free $b$-cube give cancellation over every field.
* `Block.project` chooses the weights separately for each target cube
  and tensors them. Only blocks with at least $b$ fixed positions can
  affect the projected function. Each nonzero value has a witness.
* `Block.lower` projects each cube inference. Its conclusion is a
  derivation of degree at most $\lfloor D/b\rfloor$ on the original bits.
  This step uses the cube structure of the simulated proof. It makes no
  general assertion about projecting arbitrary polynomial calculus proofs.

If $s\le 2^{ad}$, the projected degree is strictly below $d$.
`Block.compress` translates the result to ordinary polynomial calculus.

Run `bash check.sh` in this directory to build the pinned project and
compare the axiom dependencies with the audit record.
