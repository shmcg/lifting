import Lifting.Analytic.SlackSeparation

/-!
A single polynomial square suffices for the upper bound of Corollary 8.7.
The normalized Fejér kernel F k at a dyadic length 2^k obeys
G k = 4^k F k, x D k = 1 - F k. Keep the quotient as a polynomial by
accumulating the differences between successive kernels.
-/
noncomputable section
namespace CliquePSD
open Balanced

def G : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, x => 4 * G k x * (1 - x^2 * G k x)

def F : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, x => F k x * (1 - x^2 * G k x)

def D : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k+1, x => D k x + x * F k x * G k x

def root {n : ℕ} (k : ℕ) (z : Word n) :=
  OddMid.signs z - D k (OddMid.signs z / n) / (4*n)

end CliquePSD
