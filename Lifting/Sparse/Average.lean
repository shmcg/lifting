import Lifting.Sparse.Fiber
import Lifting.Sparse.Basic
import Lifting.Sparse.Gram

/-!
# Averaging the shifted Gram decomposition

Condition on a latent word and introduce a fresh, uniform word of swaps.
The estimate on each orbit comes from the Walsh convolution bound. Averaging
over the latent word restores the original correlation and yields a budget
in terms of the two fourth moments.
-/
noncomputable section
namespace Arbitrary.Sparse
open Finset Matrix
open Balanced (Word fourier)
open Balanced.Swap (DegreeLT frobSq)
open scoped BigOperators

variable {n d r : ℕ}

/-- Combining different families of roots does not cost the number of families. -/
lemma budget_average {T : Type} [Fintype T] (m : T → ℝ) (hm : ∀ t, 0 ≤ m t)
    (q : T → Word n → ℝ) (b : T → ℝ) (h : ∀ t, Budget d (q t) (b t))
    {L : ℝ} (hL : (∑ t, m t * b t) ≤ L) :
    Budget d (fun z => ∑ t, m t * q t z) L := by
  classical
  unfold Budget at h
  choose I inst a p hp using h
  let _ : ∀ t, Fintype (I t) := inst
  refine ⟨Sigma I, inferInstance, fun u => m u.1 * a u.1 u.2, fun u => p u.1 u.2,
    fun u => mul_nonneg (hm u.1) ((hp u.1).1 u.2),
    fun u => (hp u.1).2.1 u.2, ?_, ?_⟩
  · intro z
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun t _ => ?_
    rw [(hp t).2.2.1 z, Finset.mul_sum]
    exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  · rw [Fintype.sum_sigma]
    refine le_trans (sum_le_sum fun t _ => ?_) hL
    simpa only [Finset.mul_sum, mul_assoc] using
      mul_le_mul_of_nonneg_left (hp t).2.2.2 (hm t)

private lemma mean_product (a b : Word n → ℝ) :
    (𝔼 t, a t) * (𝔼 t, b t) ≤ (𝔼 t, a t ^ 2) + (𝔼 t, b t ^ 2) := by
  have ha := Balanced.variance_nonneg a
  have hb := Balanced.variance_nonneg b
  unfold Balanced.variance at ha hb
  linarith only [ha, hb, two_mul_le_add_sq (𝔼 t, a t) (𝔼 t, b t),
    sq_nonneg (𝔼 t, a t), sq_nonneg (𝔼 t, b t)]

variable {X Y : Type} [Fintype X] [Fintype Y] (G : Gadget X Y) [Regular G]

lemma average_twist (f : (Fin n → Latent X Y) → ℝ) :
    (∑ w, mass G w * (𝔼 t, f (twist t w))) = ∑ w, mass G w * f w := by
  simp only [mul_expect, ← expect_sum_comm, sum_twist, Fintype.expect_const]

variable {J K : Type} [Fintype J] [Fintype K]

theorem budget_pair (F : (Fin n → Latent X Y) → Matrix J (Fin r) ℝ)
    (H : (Fin n → Latent X Y) → Matrix K (Fin r) ℝ)
    (hF : ∀ i j, DegreeLT d (fun w => F w i j))
    (hH : ∀ i j, DegreeLT d (fun w => H w i j))
    {D E : ℝ}
    (hD : (∑ w, mass G w * (frobSq (F w))^2) ≤ D)
    (hE : (∑ w, mass G w * (frobSq (H w))^2) ≤ E) :
    Budget d (fun z => ∑ w, mass G w *
      (((F w)ᴴ * F w) * ((H (twist z w))ᴴ * H (twist z w))).trace) (9^d * (D+E)) := by
  let f (z : Word n) (w : Fin n → Latent X Y) :=
    (((F w)ᴴ * F w) * ((H (twist z w))ᴴ * H (twist z w))).trace
  let q (w : Fin n → Latent X Y) (z : Word n) := 𝔼 t, f z (twist t w)
  let a (w : Fin n → Latent X Y) := frobSq (F w)
  let b (w : Fin n → Latent X Y) := frobSq (H w)
  let cost (w : Fin n → Latent X Y) :=
    (9 : ℝ)^d * ((𝔼 t, a (twist t w) ^ 2) + (𝔼 t, b (twist t w) ^ 2))
  have hq : (fun z => ∑ w, mass G w * f z w) =
      (fun z => ∑ w, mass G w * q w z) :=
    funext fun z => (average_twist G (f z)).symm
  change Budget d (fun z => ∑ w, mass G w * f z w) _
  rw [hq]
  apply budget_average (mass G) (mass_nn G) q cost
  · intro w
    let pick (i : Fin n) (s : Bool) := if s then σ (w i) else w i
    obtain ⟨I,inst,p,hp,he,hb⟩ := gram_roots
      (fun t => F (twist t w)) (fun t => H (twist t w))
      (fun i j => (hF i j).comp pick) (fun i j => (hH i j).comp pick)
    refine ⟨I, inst, fun _ => 1, p, fun _ => zero_le_one, hp, ?_, ?_⟩
    · intro z
      simpa only [q, f, twist_twist, one_mul] using he z
    · simp only [one_mul]
      refine hb.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mean_product (fun t => a (twist t w)) (fun t => b (twist t w))) (by positivity)
  · unfold cost
    simp_rw [mul_left_comm (mass G _) ((9 : ℝ)^d), ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [mul_add, sum_add_distrib]
    rw [average_twist G (fun v => a v ^ 2), average_twist G (fun v => b v ^ 2)]
    exact add_le_add hD hE

end Arbitrary.Sparse
