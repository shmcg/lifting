/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Base
@[expose] public section

noncomputable section
namespace UAM
def site {n : ℕ} (D X : W n) (t : Fin n) (b : Bool) := pin (gate D X) t b
variable {α β : Type} [Fintype α] [Fintype β]
theorem avg_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)
theorem avg_nonneg {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun i _ => h i) (by positivity)
theorem avg_const [Nonempty α] (x : ℝ) : avg (fun _ : α => x) = x := by
  simp [avg]
theorem avg_add (f g : α → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, add_div]
theorem avg_sub (f g : α → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, sub_div]
theorem avg_mul (c : ℝ) (f : α → ℝ) : avg (fun x => c * f x) = c * avg f := by
  simp [avg, ← Finset.mul_sum, mul_div_assoc]
theorem avg_mul_right (f : α → ℝ) (c : ℝ) : avg (fun x => f x * c) = avg f * c := by
  simp [avg, ← Finset.sum_mul, div_mul_eq_mul_div]
theorem avg_sum (f : α → β → ℝ) : avg (fun x => ∑ i, f x i) = ∑ i, avg (fun x => f x i) := by
  simp only [avg, div_eq_mul_inv, ← Finset.sum_mul]; rw [Finset.sum_comm]
theorem avg_comm (f : α → β → ℝ) : avg (fun x => avg (fun y => f x y)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg, div_eq_mul_inv, ← Finset.sum_mul]; rw [Finset.sum_comm]; ring
end UAM
