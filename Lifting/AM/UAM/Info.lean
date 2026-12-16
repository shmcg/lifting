/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Base

/-!
# A direct-sum estimate for a channel on a uniform cube

Use a product density tilted toward the best predictor for each coordinate
given the transcript. For each transcript the density averages to one.
The inequality `log u ≤ u - 1` applied to the density divided by the
number of transcripts gives the logarithmic cost after averaging.
-/

@[expose] public section

noncomputable section
namespace UAM
namespace Channel

variable {n : ℕ} {T : Type} [Fintype T]

private def bit (b : Bool) : ℝ := if b then -1 else 1

private theorem pin_diff (i : Fin n) (f : W n → ℝ) :
    avg (fun x => f (pin x i false)) - avg (fun x => f (pin x i true)) =
      avg (fun x => 2 * bit (x i) * f x) := by
  let g (x : W n) := bit (x i) * f x
  let j (x : W n) := pin x i (!(x i))
  have hj : Function.Involutive j := by
    intro x
    simp [j, pin, Function.update_idem, Function.update_eq_self]
  have hsum : ∑ x, g (j x) = ∑ x, g x :=
    Fintype.sum_bijective j hj.bijective _ _ (fun _ => rfl)
  have hdiff (x : W n) : f (pin x i false) - f (pin x i true) = g x + g (j x) := by
    have hu : pin x i (x i) = x := Function.update_eq_self i x
    cases e : x i <;> rw [e] at hu <;>
      simp [j, g, bit, e, hu, show ∀ b, pin x i b i = b from fun b => Function.update_self ..] <;> ring
  have twice (x : W n) : 2 * bit (x i) * f x = 2 * g x := by simp [g, mul_assoc]
  unfold avg
  rw [← sub_div, ← Finset.sum_sub_distrib]
  simp_rw [hdiff, twice]
  rw [Finset.sum_add_distrib, hsum, ← Finset.mul_sum, two_mul]

private def signChoice (s : ℝ) : ℝ := if 0 ≤ s then 1 else -1

private theorem signChoice_mul (s : ℝ) : signChoice s * s = |s| := by
  unfold signChoice
  split
  · next h => simp [abs_of_nonneg h]
  · next h => simp [abs_of_neg (lt_of_not_ge h)]

private def tilt (s : ℝ) (b : Bool) : ℝ := 1 + signChoice s * bit b / 4000

private theorem tilt_pos (s : ℝ) (b : Bool) : 0 < tilt s b := by
  cases b <;> unfold tilt signChoice <;> split <;> norm_num [bit]

private theorem log_tilt (s : ℝ) (b : Bool) :
    signChoice s * (2 * bit b) ≤ 1/1000 + 8000 * Real.log (tilt s b) := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (tilt_pos s b))
  rw [Real.log_inv] at h
  cases b <;> unfold tilt signChoice at * <;> split_ifs at * <;> norm_num [bit] at * <;> linarith

private def dens (s : Fin n → ℝ) (x : W n) := ∏ i, tilt (s i) (x i)

private theorem dens_pos (s : Fin n → ℝ) (x : W n) : 0 < dens s x :=
  Finset.prod_pos fun _ _ => tilt_pos _ _

private theorem dens_sum (s : Fin n → ℝ) : (∑ x, dens s x) = (Fintype.card (W n) : ℝ) := by
  have h (i : Fin n) : (∑ b, tilt (s i) b) = 2 := by
    rw [Fintype.sum_bool]; simp [tilt, bit]; ring
  unfold dens W
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun i b => tilt (s i) b)]
  simp only [h]; simp

private theorem tilt_total (s : Fin n → ℝ) (x : W n) (m : ℝ) (hm : 0 < m) :
    ∑ i, signChoice (s i) * (2 * bit (x i)) ≤
      (n : ℝ)/1000 + 8000 * Real.log m - 8000 + 8000 * (dens s x / m) := by
  have h := Real.log_le_sub_one_of_pos (div_pos (dens_pos s x) hm)
  rw [Real.log_div (dens_pos s x).ne' hm.ne', dens,
    Real.log_prod (fun i _ => (tilt_pos (s i) (x i)).ne')] at h
  have g := Finset.sum_le_sum (s := Finset.univ) (fun i _ => log_tilt (s i) (x i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at g
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at g
  unfold dens
  linarith

private theorem weighted_total [Nonempty T] (s : T → Fin n → ℝ) (x : W n)
    (p : T → ℝ) (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1) :
    ∑ z, (∑ i, signChoice (s z i) * (2 * bit (x i))) * p z ≤
      (n : ℝ)/1000 + 8000 * Real.log (Fintype.card T) - 8000 +
      (8000 / (Fintype.card T : ℝ)) * ∑ z, dens (s z) x := by
  classical
  let m : ℝ := Fintype.card T
  let b : ℝ := n/1000 + 8000 * Real.log m - 8000
  have hm : 0 < m := by unfold m; exact_mod_cast (Fintype.card_pos (α := T))
  calc
    _ ≤ ∑ z, (b * p z + (8000 / m) * dens (s z) x) := by
      refine Finset.sum_le_sum (fun z _ => ?_)
      have hz : p z ≤ 1 := by
        rw [← hs]
        exact Finset.single_le_sum (f := p) (fun a _ => hp a) (Finset.mem_univ z)
      have hu := mul_le_mul_of_nonneg_right (tilt_total (s z) x m hm) (hp z)
      dsimp [b]
      refine hu.trans ?_
      rw [add_mul]
      apply add_le_add_right
      calc
        _ ≤ 8000 * (dens (s z) x / m) * 1 :=
          mul_le_mul_of_nonneg_left hz (by have := dens_pos (s z) x; positivity)
        _ = _ := by ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs, mul_one]

private theorem meas_total [Nonempty T] (s : T → Fin n → ℝ)
    (P : W n → T → ℝ) (hp : ∀ x z, 0 ≤ P x z) (hs : ∀ x, ∑ z, P x z = 1) :
    avg (fun x => ∑ z, (∑ i, signChoice (s z i) * (2 * bit (x i))) * P x z) ≤
      (n : ℝ)/1000 + 8000 * Real.log (Fintype.card T) := by
  have hm : 0 < (Fintype.card T : ℝ) := by exact_mod_cast (Fintype.card_pos (α := T))
  have hn : 0 < (Fintype.card (W n) : ℝ) := by exact_mod_cast (Fintype.card_pos (α := W n))
  unfold avg
  rw [div_le_iff₀ hn]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun x _ => weighted_total s x (P x) (hp x) (hs x))).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  simp only [dens_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply le_of_eq
  field_simp
  ring

end Channel
open Channel

/-- A finite direct sum bound for distinguishing fixed bits via a channel. -/
theorem channel_bound {n : ℕ} {T : Type} [Fintype T] [Nonempty T]
    (P : W n → T → ℝ) (hp : ∀ x z, 0 ≤ P x z) (hs : ∀ x, ∑ z, P x z = 1) :
    (∑ i : Fin n, ∑ z, |avg (fun x => P (pin x i false) z) - avg (fun x => P (pin x i true) z)|) ≤
      (n : ℝ) / 1000 + 8000 * Real.log (Fintype.card T) := by
  let s (z : T) (i : Fin n) :=
    avg (fun x => P (pin x i false) z) - avg (fun x => P (pin x i true) z)
  refine le_trans (le_of_eq ?_) (meas_total s P hp hs)
  change ∑ i, ∑ z, |s z i| = _
  have heq (i : Fin n) (z : T) : |s z i| = signChoice (s z i) * avg (fun x => 2 * bit (x i) * P x z) := by
    rw [← signChoice_mul]
    congr 1
    exact pin_diff i (fun x => P x z)
  simp_rw [heq]
  rw [Finset.sum_comm]
  unfold avg
  simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm (s := Finset.univ (α := W n))]
  apply Finset.sum_congr rfl
  intro z _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]
  simp only [mul_assoc]

end UAM
