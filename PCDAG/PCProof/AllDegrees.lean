import PCProof.PCBudget
import PCProof.PCExceptions
import PCProof.PCRecouple
import PCProof.PCWitnesses
import PCProof.PCThinning

/-!
# Arbitrary-degree rectangle DAG lifting, in progress

The endpoint `PCAll.pc_of_per_request` proves the syntactic PC conclusion
under a probabilistic assumption, `PCAll.PerRequest`. No restriction on
the number of variables appears in this implication. The projection,
entropy, pruning, dimension and thinning modules give parts of the argument
for constructing this law. See `AllDegrees.md` for the remaining steps.
-/
