import RR.Bounds

/-!
# Refined depth estimate

Substituting a cubic packing bound with one logarithmic factor into the
two-counter tree estimate gives a degree-21 bound with six logarithmic factors.
-/

namespace RR

def sharpPack (K : ℕ) := 2^30 * (K + 1)^3 * (Nat.clog 2 (K + 1) + 1)

private theorem sharpPack_le (K : ℕ) :
    sharpPack K + 1 ≤ 2^31 * (K + 1)^3 * (Nat.clog 2 (K + 1) + 1) := by
  have hp : 0 < sharpPack K := by unfold sharpPack; positivity
  calc
    sharpPack K + 1 ≤ 2 * sharpPack K := by omega
    _ = _ := by unfold sharpPack; ring

/-- The refined packing estimate yields the sharper exponent in the depth bound. -/
theorem depthBound_sharp (K : ℕ) :
    depthBound K (sharpPack K) (loadMax (sharpPack K)) ≤
      2^207 * (K + 1)^21 * (Nat.clog 2 (K + 1) + 1)^6 := by
  calc
    _ ≤ 2^9 * loadMax (sharpPack K)^2 * (sharpPack K + 1)^2 * (K + 1)^3 :=
      depthBound_le_poly K _ (by unfold loadMax; positivity)
    _ = 2^21 * (sharpPack K + 1)^6 * (K + 1)^3 := by unfold loadMax; ring
    _ ≤ 2^21 * (2^31 * (K + 1)^3 * (Nat.clog 2 (K + 1) + 1))^6 * (K + 1)^3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (sharpPack_le K) _))
    _ = 2^207 * (K + 1)^21 * (Nat.clog 2 (K + 1) + 1)^6 := by ring

end RR
