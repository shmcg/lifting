/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section
namespace UAM
abbrev W (n : ℕ) := Fin n → Bool
def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ := (∑ x, f x) / (Fintype.card α : ℝ)
def gate {n : ℕ} (D X : W n) : W n := fun i => D i && X i
def rev {n : ℕ} (D : W n) : W n := fun i => !(D i)
def pin {n : ℕ} (X : W n) (i : Fin n) (b : Bool) : W n := Function.update X i b
def flip {n : ℕ} (D : W n) (t : Fin n) : W n := Function.update D t (!(D t))
def apart {n : ℕ} (x y : W n) : Prop := ∀ t, x t = true → y t = false
def tri (x y : ℝ) : ℝ := (x-y)^2/(x+y)
def tau (c : ℕ) : ℝ := 1/(10000*((c:ℝ)+1))
structure Cover (n c : ℕ) where
  A : W n → Fin (2^c) → Bool
  B : W n → Fin (2^c) → Bool
  uniq : ∀ x y, apart x y → ∀ i j, A x i = true → B y i = true → A x j = true → B y j = true → i = j

def run {M : Type} (K : List M → M → ℝ) (h : List M) : (r : ℕ) → (Fin r → M) → ℝ
 | 0, _ => 1
 | r+1, z => K h (z 0) * run K (z 0 :: h) r (fun i => z i.succ)
end UAM
