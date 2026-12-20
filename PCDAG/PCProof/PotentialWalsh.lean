import PCProof.TseitinSigns
import Mathlib.Tactic.Ring

/-! Walsh transform on pairs of binary polynomials. -/

namespace PCL.Walsh
open Finset

abbrev Bit := ZMod 2
abbrev W (n : ℕ) := Fin n → Bit
abbrev V (n : ℕ) := W n × W n
abbrev Act := Bool × Bool × Bool

variable {n : ℕ}

def dot (x y : W n) : Bit := ∑ i, x i * y i
def pair (x y : V n) : Bit := dot x.1 y.1 + dot x.2 y.2
def unit (i : Fin n) : W n := fun j => if i = j then 1 else 0
def walsh (f : V n → ℚ) (w : V n) : ℚ := ∑ x, f x * TS.sign (pair x w)

def gap (c : Bool) : ℕ := if c then 2 else 1
def shift (c : Bool) (x : W n) : W n :=
  fun i => if gap c ≤ i.val then x ⟨i.val - gap c, by omega⟩ else 0
def rshift (c : Bool) (x : W n) : W n :=
  fun i => dot (shift c (unit i)) x
def top (c : Bool) : W n :=
  fun i => if i.val + gap c = n then 1 else 0

/-- Dual shift acts on the second coordinate if s, on the first otherwise. -/
def shear (s c : Bool) (w : V n) : V n :=
  if s then (w.1, w.2 + shift c w.1) else (w.1 + shift c w.2, w.2)
def delta (s c : Bool) : V n := if s then (top c, 0) else (0, top c)
def move (a : Act) (x : V n) : V n :=
  if a.1 then x + delta a.2.1 a.2.2 else
  if a.2.1 then (x.1 + rshift a.2.2 x.2, x.2) else (x.1, x.2 + rshift a.2.2 x.1)

lemma add_self (x : Bit) : x + x = 0 := by revert x; decide
lemma W_add_self (x : W n) : x + x = 0 := funext fun i => add_self (x i)
lemma V_add_self (x : V n) : x + x = 0 := Prod.ext (W_add_self _) (W_add_self _)

lemma shear_invol (s c : Bool) (w : V n) : shear s c (shear s c w) = w := by
  cases s <;> simp [shear, add_assoc, W_add_self]

lemma move_invol (a : Act) (x : V n) : move a (move a x) = x := by
  rcases a with ⟨(_|_),(_|_),c⟩ <;> simp [move,add_assoc,W_add_self,V_add_self]

end PCL.Walsh

