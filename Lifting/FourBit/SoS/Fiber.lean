module

public import Lifting.FourBit.Selector
public import Lifting.Balanced.SOSMain
public import Lifting.FourBit.SoS.Recovery

/-! # The four-bit selector meets the rank criterion for balanced SoS recovery. -/

@[expose] public section

namespace SOSLift
open Gadget

theorem selector_rank : 2 ≤ (Matrix.of selector.g).rank := by
  apply (Balanced.not_factorable_iff_rank selector).mp
  rintro ⟨a,b,_,_,h⟩
  have he : selector.g 0 0 * selector.g 1 1 = selector.g 0 1 * selector.g 1 0 := by
    simp_rw [h]; ring
  norm_num [selector, Balanced.sgn, bit] at he

end SOSLift
