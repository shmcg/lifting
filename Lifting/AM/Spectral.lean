/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.SpectralDisj
public import Lifting.AM.SpectralNodes

/-! # An exponentially small rectangle bound for disjointness -/

public section

namespace Cslib.Communication.Hierarchy.AM

/-- On n-bit disjointness there is a signed test of constant gap and rectangle
bound 2⁻ᵈ whenever 300000 (d+3)² ≤ n. No rigidity or other external assumption
enters this result. -/
theorem disj_separator {n d : ℕ} (hn : 300000 * (d+3)^2 ≤ n) :
    Nonempty (Separator (disj n) d) := by
  let m := 100000 * (d+3)^2
  have hmn : 3*m ≤ n := by unfold m; omega
  obtain ⟨I, hI, p, a, hp, ha, h⟩ := exists_signed_nodes m (d+2) le_rfl
  exact Spectral.reduce_disj hmn (Spectral.apartSeparator hp ha h)

end Cslib.Communication.Hierarchy.AM
