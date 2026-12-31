import Lifting.Arbitrary.Noise

/-!
Moment identities for the exact finite mixture of sparse SOS roots.
A draw is a signed Walsh character, scaled by the Fourier norm of the
root.  The proof uses the first and second moments and avoids a sample
space of tuples.
-/

noncomputable section
namespace Arbitrary.Sparse
open Finset
open scoped BigOperators
open Balanced (Word chi fourier)
open Balanced.Swap (inversion DegreeLT)

variable {n : ℕ}

def drawSign (a : ℝ) : ℝ := if 0 ≤ a then 1 else -1

lemma abs_mul_drawSign (a : ℝ) : |a| * drawSign a = a := by
  simp only [drawSign]
  split
  · next h => rw [abs_of_nonneg h, mul_one]
  · next h => rw [abs_of_neg (not_le.mp h)]; ring

lemma drawSign_sq (a : ℝ) : drawSign a ^ 2 = 1 := by
  unfold drawSign
  split <;> norm_num

lemma walsh_sq (s : Finset (Fin n)) (z : Word n) : chi s z ^ 2 = 1 := by
  rw [← sq_abs, Arbitrary.chi_abs, one_pow]

lemma draw_step {I : Type} [Fintype I] (w Y : I → ℝ) (a t p B : ℝ)
    (hw : ∑ i, w i = 1) (hp : ∑ i, w i * Y i = p)
    (hB : ∀ i, Y i ^ 2 = B) :
    (∑ i, w i * ((a + Y i + t * p)^2 + t * (B - p^2))) =
    (a + (t + 1)*p)^2 + (t+1)*(B - p^2) := by
  calc
    _ = ∑ i, (w i * ((a + t * p)^2 + t * (B - p^2) + B) +
          w i * Y i * (2 * (a + t*p))) := by
      refine sum_congr rfl fun i _ => ?_
      rw [← hB i]
      ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, hw, hp]
      ring

lemma walsh_moment {p : Word n → ℝ} {L : ℝ}
    (hL : L = ∑ s, |fourier p s|) (hl : 0 < L) (z : Word n) (c t : ℝ) :
    (∑ s, (|fourier p s| / L) * ((c + (L * drawSign (fourier p s)) * chi s z +
      t * p z)^2 + t * (L^2 - p z ^ 2))) =
    (c + (t + 1) * p z)^2 + (t + 1) * (L^2 - p z ^ 2) := by
  apply draw_step (fun s => |fourier p s| / L)
    (fun s => L * drawSign (fourier p s) * chi s z)
  · rw [← sum_div, ← hL, div_self hl.ne']
  · rw [← inversion p z]
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hl.ne', abs_mul_drawSign]
  · intro s
    rw [mul_pow, mul_pow, drawSign_sq, walsh_sq]
    ring

end Arbitrary.Sparse
