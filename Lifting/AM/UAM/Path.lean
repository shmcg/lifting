/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Model
@[expose] public section

noncomputable section
namespace UAM
def rounds (c : ℕ) : ℕ := 20 * (c+1)
abbrev Trace (c : ℕ) := Fin (rounds c) → Pair c
abbrev Flags := Bool × Bool
abbrev Out (c : ℕ) := Trace c × Flags × Flags
variable {c : ℕ}
def aliceFlags (A : Lab c → Bool) {r : ℕ} (z : Fin r → Pair c) : Flags :=
  (decide (∀ i, A (z i).1 = true), decide (∃ i, A (z i).2 = true))
def bobFlags (B : Lab c → Bool) {r : ℕ} (z : Fin r → Pair c) : Flags :=
  (decide (∀ i, B (z i).2 = true), decide (∃ i, B (z i).1 = true))
def event (ω : Out c) : Bool := ω.2.1.1 && ω.2.2.1 && (ω.2.1.2 || ω.2.2.2)
def passed (A B : Lab c → Bool) (z : Trace c) : Bool :=
  event (z, aliceFlags A z, bobFlags B z)
def Along {M : Type} (p : List M → M → Prop) (h : List M) : {r : ℕ} → (Fin r → M) → Prop
 | 0, _ => True
 | _+1, z => p h (z 0) ∧ Along p (z 0 :: h) (fun i => z i.succ)
end UAM
