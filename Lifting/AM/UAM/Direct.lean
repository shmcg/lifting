/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Info
public import Lifting.AM.UAM.Average

/-!
## Moving one neutral bit

The two evaluations of the channel use different splits. We pass each
one through the direct-sum estimate for a fixed split by conditioning that
split at the tested site. This costs a factor of two.
-/

@[expose] public section

noncomputable section
namespace UAM

variable {n : ℕ} {Z : Type}

/-- Output law when the players use split `d` and the input split `D`
    is overridden at site `t` with the two prescribed bits. -/
def law (P : W n → W n → W n → Z → ℝ) (d D : W n) (t : Fin n) (a b : Bool) (z : Z) : ℝ :=
  avg (fun X => avg (fun Y => P d (site D X t a) (site (rev D) Y t b) z))

namespace Channel

theorem pin_on (D X : W n) (t : Fin n) (b : Bool) :
    gate (pin D t true) (pin X t b) = site D X t b := by
  funext i
  by_cases h : i = t
  · subst i; simp [site, pin, gate]
  · simp [site, pin, gate, Function.update_of_ne h]

theorem pin_off (D X : W n) (t : Fin n) :
    gate (pin D t false) X = site D X t false := by
  funext i
  by_cases h : i = t
  · subst i; simp [site, pin, gate]
  · simp [site, pin, gate, Function.update_of_ne h]

theorem rev_update (D : W n) (t : Fin n) (b : Bool) :
    rev (pin D t b) = pin (rev D) t (!b) := by
  funext i
  by_cases h : i = t
  · subst i; simp [pin, rev]
  · simp [pin, rev, Function.update_of_ne h]

variable [Fintype Z] [Nonempty Z]

theorem pin_avg (t : Fin n) (b : Bool) (f : W n → ℝ) (hf : ∀ D, 0 ≤ f D) :
    avg (fun D => f (pin D t b)) ≤ 2 * avg f := by
  let j (x : W n) := pin x t (!(x t))
  have hj : Function.Involutive j := by
    intro x
    simp [j, pin, Function.update_idem, Function.update_eq_self]
  have hsum : ∑ x, f (j x) = ∑ x, f x :=
    Fintype.sum_bijective j hj.bijective _ _ (fun _ => rfl)
  have point (x : W n) : f (pin x t b) ≤ f x + f (j x) := by
    by_cases h : x t = b
    · rw [← h, show pin x t (x t) = x from Function.update_eq_self t x]
      exact le_add_of_nonneg_right (hf _)
    · have h' : b = !(x t) := by cases htx : x t <;> cases b <;> simp_all
      rw [h']
      exact le_add_of_nonneg_left (hf _)
  unfold avg
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => point x
  rw [Finset.sum_add_distrib, hsum, ← two_mul] at h
  exact h

private theorem pin_channel_bound (F : W n → W n → Z → ℝ) (b : Bool)
    (hp : ∀ D x z, 0 ≤ F D x z) (hs : ∀ D x, ∑ z, F D x z = 1) :
    (∑ t : Fin n, avg (fun D =>
      ∑ z, |avg (fun x => F (pin D t b) (pin x t false) z) -
        avg (fun x => F (pin D t b) (pin x t true) z)|)) ≤
        2 * ((n : ℝ) / 1000 + 8000 * Real.log (Fintype.card Z)) := by
  let d (t : Fin n) (D : W n) : ℝ :=
    ∑ z, |avg (fun x => F D (pin x t false) z) - avg (fun x => F D (pin x t true) z)|
  have hsum : ∀ D, ∑ t, d t D ≤ (n : ℝ) / 1000 + 8000 * Real.log (Fintype.card Z) :=
      fun D => channel_bound (F D) (hp D) (hs D)
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) fun t _ =>
    pin_avg t b (d t) (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)) ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← avg_sum (fun D t => d t D)]
  exact le_trans (avg_mono hsum) (le_of_eq (avg_const _))

end Channel
open Channel

/-- Summed one-bit variation for the two common-split transcript laws. -/
theorem law_direct {n : ℕ} {Z : Type} [Fintype Z] [Nonempty Z]
    (P : W n → W n → W n → Z → ℝ)
    (hp : ∀ d x y z, 0 ≤ P d x y z) (hs : ∀ d x y, ∑ z, P d x y z = 1) :
    (∑ t : Fin n, avg (fun D =>
        (∑ z, |law P (pin D t true) D t false false z - law P (pin D t true) D t true false z|) +
        (∑ z, |law P (pin D t false) D t false false z - law P (pin D t false) D t false true z|))) ≤
      (n : ℝ)/100 + 40000 * (Real.log (Fintype.card Z)+1) := by
  let F (D X : W n) (z : Z) := avg (fun Y => P D (gate D X) (gate (rev D) Y) z)
  let G (D Y : W n) (z : Z) := avg (fun X => P D (gate D X) (gate (rev D) Y) z)
  have fa := pin_channel_bound F true
    (fun _ _ _ => avg_nonneg fun _ => hp _ _ _ _)
    (by intro D X; unfold F; rw [← avg_sum]; simp only [hs, avg_const])
  have gb := pin_channel_bound G false
    (fun _ _ _ => avg_nonneg fun _ => hp _ _ _ _)
    (by intro D Y; unfold G; rw [← avg_sum]; simp only [hs, avg_const])
  have ha (D : W n) (t : Fin n) (a : Bool) (z : Z) :
      law P (pin D t true) D t a false z =
      avg (fun X => F (pin D t true) (pin X t a) z) := by
    simp only [law, F, pin_on, rev_update, Bool.not_true, pin_off]
  have hb (D : W n) (t : Fin n) (b : Bool) (z : Z) :
      law P (pin D t false) D t false b z =
      avg (fun Y => G (pin D t false) (pin Y t b) z) := by
    simp only [law, G, pin_off, rev_update, Bool.not_false, pin_on]
    exact avg_comm _
  have hcard : (1 : ℝ) ≤ Fintype.card Z := by
    exact_mod_cast (show 1 ≤ Fintype.card Z from Fintype.card_pos)
  simp_rw [ha, hb, avg_add]
  rw [Finset.sum_add_distrib]
  linarith only [fa, gb, Real.log_nonneg hcard, Nat.cast_nonneg (α := ℝ) n]

end UAM
