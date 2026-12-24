module

public import Lifting.Conical.MaskedIP

/-! # The 15-bit masked inner product in word coordinates -/

@[expose] public section

namespace Collision

/-- Each party supplies 14 payload bits and one mask. -/
abbrev Symbol := Cslib.BitString 14 × Bool

/-- One party's share of `n` words of length `ℓ`. -/
abbrev Raw (n ℓ : ℕ) := Fin n → Fin ℓ → Symbol

/-- The logical words corresponding to a distributed input. -/
def z {n ℓ : ℕ} (x y : Raw n ℓ) (i : Fin n) (j : Fin ℓ) : Bool :=
  Cslib.Communication.Conical.maskedIP (x i j) (y i j)

end Collision
