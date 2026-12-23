# Lifting below linear degree

The goal is a single finite Index alphabet for all input lengths, relations
and fields. The target inequality is PC degree at most 256 times the ceiling
of log base two of twice the rectangle DAG size.

**Current endpoint.** `PCAll.pc_of_per_request` derives 1 by ordinary
polynomial calculus from a DAG and a `PerRequest` distribution on the
coupled samples. This hypothesis remains open in the formalization.
The existing unconditional theorem `PCL.lifting` covers linear degree.

| Part of the proof | Lean entry point | Scope |
| --- | --- | --- |
| Random projection | `projection_moment`, `badMass_le` | Direct induction works for reveal probability p with p(2a+1) ≤ 1. |
| Weighted removal | `Removal.removal_of_bridges` | Takes two entropy estimates for a common intermediate law. |
| Erasure graph | `Erase.small_cover` | Assumes entropy contraction. At p = 1/4096 the stronger projection bound permits a = 2000, absorbing the factor two in greedy saturation. |
| One pass through the DAG | `Pruning.valid_off_exceptions`, `Pruning.exception_mass` | Builds physical lists. One exceptional set covers all root and child requests, of mass at most s / 10^(r+1) given the vertex covers. |
| Duality and holes | `supported_witness`, `average_dimension`, `layer_mass` | Separates a failed span, bounds dimension by sampling Hamming balls, and sums layer bounds. |
| Row sampling | `Thinning.fair_owner`, `Thinning.product_thinning` | At 32768 addresses activation is fair after mask averaging. Joint masses avoid conditioning on null events. |
| DAG assembly | `assemble`, `index_of_witnesses`, `pc_of_per_request` | Pulls back the actual crossed gadget, handles overlapping child rectangles, and converts span witnesses to the existing syntactic PC system. |

All names are relative to `PCAll`. The proof still needs the erasure-channel
entropy estimates and the construction of the common law with the stated
marginal bounds. In particular, one must connect the local span witnesses
to the dimension estimate after projection and check the joint law of
the two players' masks, symbols and read addresses.

Run `bash check.sh` in this directory to build the pinned project and
compare the theorem dependencies with the audit record. The new sources
are imported by `PCProof.AllDegrees`.
