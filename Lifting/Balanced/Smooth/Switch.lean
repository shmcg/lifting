module

public import Lifting.Balanced.Smooth.FinalDegree
public import Lifting.Balanced.Smooth.MatrixTransfer

@[expose] public section

noncomputable section
namespace SmoothLift.Switch
set_option linter.concreteInstances false
variable [sys : System]
open Matrix Real Finset FinalDegree Tensor
open scoped MatrixOrder
abbrev W (n : ℕ) := Fin n → I
abbrev R (n : ℕ) := Fin n → Option I

def weight (p : ℝ) (z : I) : Option I → ℝ
  | none => 1
  | some j => kernelAll p z j

def row (p : ℝ) (z : I) : Option I → I → ℝ
  | none => kernelAll p z
  | some j => fun i => (if i = j then 1 else 0) - kernelAll p z i

def flag : Option I → ℝ
  | none => 0
  | some _ => 1

variable {n : ℕ} {m r : Type} [Fintype m] [Fintype r]

def count (j : R n) : ℝ := ∑ i, flag (j i)

def coeff (a b : ℝ) (z : W n) (j : R n) (x : W n) :=
  ∏ i, row (a/b) (z i) (j i) (x i)

def prob (a b : ℝ) (z : W n) (j : R n) :=
  ∏ i, weight (a/b) (z i) (j i)

def Kmat (a b : ℝ) (F : W n → Matrix m r ℝ) (z : W n) : Matrix m r ℝ :=
  ∑ x, (∏ i, kernelAll (a/b) (z i) (x i)) • F x

def cut (a b L : ℝ) (F : W n → Matrix m r ℝ) (z : W n) : Matrix (R n × m) r ℝ :=
  Matrix.of fun j k => if count j.1 ≤ L then
    √(prob a b z j.1) * ∑ x, coeff a b z j.1 x * F x j.2 k
    else 0

def gram (F : W n → Matrix m r ℝ) (z : W n) := (F z)ᴴ * F z

def tail (a b L : ℝ) (F : W n → Matrix m r ℝ) (z : W n) :=
  Kmat a b (gram F) z - gram (cut a b L F) z

end SmoothLift.Switch
