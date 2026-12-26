module

public import Lifting.FourBit.Signed.Signed

/-! # Signed selector on nine addresses -/

@[expose] public section

namespace FourBit.Signed

/-- Bob asks whether Alice's bit at his address agrees with the supplied bit. -/
def sel (x : Fin 9 → Bool) (y : Fin 9 × Bool) : Bool :=
  decide (x y.1 = y.2)

/-- The selector evaluated independently in each coordinate. -/
def selWord {n : ℕ} (x : Fin n → Fin 9 → Bool) (y : Fin n → Fin 9 × Bool) (i : Fin n) :=
  sel (x i) (y i)

end FourBit.Signed
