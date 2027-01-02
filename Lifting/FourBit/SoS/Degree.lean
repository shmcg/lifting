module

public import Lifting.Balanced.SOS

/-! # The common strict degree predicate

Re-export the balanced definition under the original four-bit names.
-/

@[expose] public section

namespace SOSLift
export Balanced.Swap (DegreeLT sum_closed)
namespace DegreeLT
export Balanced.Swap.DegreeLT (zero depends add smul comp rec recOn casesOn)
end DegreeLT
end SOSLift
