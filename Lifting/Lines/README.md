# Real communication for End of Line and End of Potential Line

On each graph the input specifies a flow. Conservation gives a simple
certificate that some vertex is a valid answer. After composition with
balanced Index, even a protocol that compares arbitrary private real
numbers needs many comparisons to find a valid answer.

```lean
import Lifting.Lines
open Cslib.Communication.Lifting.Lines

#check real_of_cbs
#check Host.real_lower
#check Host.degree_one
#check Host.rank_sum_le
#check Grid.sqrt_lower
#check Grid.sqrt_upper
#check Grid.degree_le_four
```

## From a selector to a communication lower bound

A selector $f$ chooses a valid answer on every input. An input is critical
when it has a unique valid answer. The assertion
`CbsAtLeast R k` in [Blocks](Blocks.lean#L64) says that for every selector
there is a critical input and at least $k$ disjoint blocks of bits, each
of which changes the selected answer when flipped.

The [transfer](Transfer.lean#L39) gives the following inequality for a
total search relation $R$ on $m$ bits.

$$
\mathrm{cbs}(R)
\le 288\,D^{\mathrm{cc}}(R\circ B_8^m)
\le 288\cdot 50{,}672\,D_{\mathbb R}(R\circ B_{16}^m).
$$

Here $B_q$ tests membership in a set of size $q/2$ on $q$ addresses.
The second step is the [16-to-8 simulation](../Index/Balanced16.lean#L161).
The first step implements the critical block sensitivity reduction
of Göös and Pitassi directly for balanced Index.

1. [Mask the inputs](Masks.lean). A public seed lets the players encode
   $z_e\oplus(x_e\land y_e)$ at each coordinate. The distribution of
   encoded inputs depends only on the resulting word.
2. [Choose a selector](Blocks.lean#L102) from the protocol's output
   distribution on each word. Use a strict majority answer if there is
   one and any realized answer otherwise. Disjoint sets leave the
   critical word unchanged. A unique intersection flips one block, so
   the original answer now appears with probability at most $1/2$.
3. [Repeat twice](Unique.lean#L82). The one-sided error falls to at
   most $1/4$. The two-party unique-disjointness theorem in the pinned
   CSLib-frontier dependency then bounds the number of blocks.

## End of Line

For [EOL](EOL.lean#L36), the input has one bit per directed edge.
Report a vertex whose pair of selected in-degree and out-degree differs
from $(0,1)$ at the start or $(1,1)$ elsewhere. Isolated vertices count.

The proof builds a family of hosts in Lean, adapting the butterfly routing
idea of Göös and Rubinstein. Use $2^n$ external addresses with $n\ge 1$.
A permutation $\pi$ routes $\pi(i)$ to each nonzero $i$. The missing
source $\pi(0)$ is the [unique answer](HostInputs.lean). Internal
vertices unused by the routing have loops.

A proposal replaces the route to $i$ by one from $\pi(0)$. With
$8n+1$ lanes at each layer, [a counting argument](HostCapacity.lean#L86)
makes at least a quarter of the proposals available. The
[exchange is reversible](HostSwap.lean#L107). Deleting the route to
$i$ on either side leaves the [same input](HostDelete.lean), but the
two unique answers differ. Thus deletion changes the selector on at
least one side. [Counting both sides](Host.lean#L37) gives at least
$2^n/8$ sensitive deletions at one input.

[Port chains](Split.lean) reduce both degrees to at most three and
preserve disjointness. The [size bounds](HostSize.lean) give
$2^n\le N\le 500(1+\lfloor\log_2 N\rfloor)^3 2^n$ and $|E|\le 3N$.
Consequently [real depth](HostBounds.lean#L88) is
$\Omega(N/(1+\log N)^3)$.

Over any field, the charge of vertex $v$ is

$$
p_v(z) = \mathbf{1}[v=s] + \sum_{e\text{ entering } v}z_e
                      - \sum_{e\text{ leaving } v}z_e .
$$

Each edge cancels in the sum over vertices. Positive critical block
sensitivity rules out a constant valid answer, giving
[degree exactly one](HostBounds.lean#L105). Each lifted edge bit has
rank at most sixteen and is charged twice, so the [tiling](EOLRank.lean)
has total rank at most $1+32|E|$.

## End of Potential Line

The [grid](GridDefs.lean) has $N=(L+2)(2L+1)$ vertices, $L\ge 1$.
Each vertex has a two-bit predecessor and a two-bit successor field.
An edge is retained when both fields agree. Each edge advances one
layer. An isolated start is an answer. Other answers are nontrivial
path sinks and sources distinct from the start.

At step $i$ an explicit path stays at its position or advances by $i$
modulo $2L+1$. After $L$ choices it takes a final straight step.
For adjacent cube words, [one intermediate input](Grid.lean) contains
the entire path choosing zero at the differing step and the other
path's detached suffix. The selector must change at one end.
Distinct directions have distinct nonzero offsets, and the
[changes are disjoint even by pointer field](Grid.lean#L176).
The [same counting lemma](Proposal.lean#L27) as for EOL now gives at
least $\lceil L/2\rceil$ sensitive blocks.

[Following the designated path](Trace.lean#L131) costs at most
$20(L+1)$ comparisons. [The two bounds](GridBounds.lean#L47) give
$\Theta(\sqrt N)$ real depth. They also hold when a sink is reported
by [naming its predecessor](GridVariant.lean#L180). The final straight
step makes those predecessors distinct for adjacent cube words.
The lower bound uses multiple paths and leaves the unique-line
promise open.

For sink outputs the same charge argument uses indicators of retained
edges. Each indicator reads at most four input bits, giving
[degree at most four](GridDegree.lean#L216) over every field.

[An additional lower bound](GridVariant.lean#L284) allows pointers to
name any position in the neighboring layer. This version uses a
variable number of bits per field. The constant-cost tracing bound
above applies to the two-bit fields.
