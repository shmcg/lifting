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
argument in `PCL.lifting`. The draft's further tradeoff allowing an
arbitrary prescribed exponent by varying the gadget is outside this proof.

Run `bash check.sh` in this directory to build the pinned project and
compare the axiom dependencies with the audit record.
