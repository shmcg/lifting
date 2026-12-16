/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Direct
public import Lifting.AM.UAM.Splice

/-!
## Changing the split at a neutral site

Convexity moves the two input averages outside the triangular discrimination.
At each endpoint of a split edge, the test fixes one split bit and one active
input bit. Removing both conditions costs a factor of four per endpoint.
-/

@[expose] public section

noncomputable section
namespace UAM
open Channel

variable {n : ℕ} {Z : Type} [Fintype Z]

/-- Total triangular discrimination between the two split choices at a 00 site. -/
def energy (P : W n → W n → W n → Z → ℝ) : ℝ :=
  ∑ t : Fin n, avg (fun D => ∑ z,
    tri (law P (pin D t true) D t false false z)
        (law P (pin D t false) D t false false z))

private def gatedCost (G : W n → W n → W n → Fin n → ℝ) (D : W n) (t : Fin n) : ℝ :=
  avg (fun X => avg (fun Y => G (gate D X) (gate (rev D) Y) D t))

private theorem endpoint (G : W n → W n → W n → Fin n → ℝ)
    (hg : ∀ x y D t, 0 ≤ G x y D t) (t : Fin n) (b : Bool) :
    avg (fun D => avg (fun X => avg (fun Y =>
      G (site D X t false) (site (rev D) Y t false) (pin D t b) t))) ≤
    4 * avg (fun D => gatedCost G D t) := by
  have step (D : W n) :
      avg (fun X => avg (fun Y =>
        G (site D X t false) (site (rev D) Y t false) (pin D t b) t)) ≤
      2 * gatedCost G (pin D t b) t := by
    unfold gatedCost
    cases b
    · rw [← avg_mul]
      refine avg_mono fun X => ?_
      have h := pin_avg t false (fun Y =>
        G (gate (pin D t false) X) (gate (rev (pin D t false)) Y) (pin D t false) t)
        (fun _ => hg _ _ _ _)
      simpa only [rev_update, Bool.not_false, pin_off, pin_on] using h
    · have h := pin_avg t false (fun X => avg (fun Y =>
        G (gate (pin D t true) X) (gate (rev (pin D t true)) Y) (pin D t true) t))
        (fun _ => avg_nonneg fun _ => hg _ _ _ _)
      simpa only [rev_update, Bool.not_true, pin_off, pin_on] using h
  have cost := pin_avg t b (fun D => gatedCost G D t)
    (fun _ => avg_nonneg fun _ => avg_nonneg fun _ => hg _ _ _ _)
  refine (avg_mono step).trans ?_
  rw [avg_mul]
  linarith only [cost]

private theorem edge_bound (P : W n → W n → W n → Z → ℝ)
    (hp : ∀ d x y z, 0 ≤ P d x y z) (G : W n → W n → W n → Fin n → ℝ)
    (h : ∀ x y D t, (∑ z, tri (P D x y z) (P (flip D t) x y z)) ≤
      G x y D t + G x y (flip D t) t) (t : Fin n) (D : W n) :
    (∑ z, tri (law P (pin D t true) D t false false z)
              (law P (pin D t false) D t false false z)) ≤
    avg (fun X => avg (fun Y =>
      G (site D X t false) (site (rev D) Y t false) (pin D t true) t +
      G (site D X t false) (site (rev D) Y t false) (pin D t false) t)) := by
  let F (b : Bool) (X Y : W n) (z : Z) :=
    P (pin D t b) (site D X t false) (site (rev D) Y t false) z
  have point (z : Z) :
      tri (law P (pin D t true) D t false false z)
          (law P (pin D t false) D t false false z) ≤
      avg (fun X => avg (fun Y => tri (F true X Y z) (F false X Y z))) := by
    unfold law
    refine (tri_avg _ _ (fun _ => avg_nonneg fun _ => hp _ _ _ _)
      (fun _ => avg_nonneg fun _ => hp _ _ _ _)).trans ?_
    exact avg_mono fun _ => tri_avg _ _ (fun _ => hp _ _ _ _) (fun _ => hp _ _ _ _)
  refine (Finset.sum_le_sum (s := Finset.univ) fun z _ => point z).trans ?_
  rw [← avg_sum]
  refine avg_mono fun X => ?_
  rw [← avg_sum]
  refine avg_mono fun Y => ?_
  have hflip : flip (pin D t true) t = pin D t false := by
    simp [flip, pin, Function.update_idem]
  have hs := h (site D X t false) (site (rev D) Y t false) (pin D t true) t
  rw [hflip] at hs
  exact hs

/-- Any per-input bound on the sum of endpoint costs bounds the energy
of the neutral-site laws, uniformly in the dimension. -/
theorem energy_bound (P : W n → W n → W n → Z → ℝ) (hp : ∀ d x y z, 0 ≤ P d x y z)
    (B : ℝ) (h : ∀ x y, ∃ G : W n → Fin n → ℝ, (∀ D t, 0 ≤ G D t) ∧
      (∀ D, ∑ t, G D t ≤ B) ∧ ∀ D t, (∑ z, tri (P D x y z) (P (flip D t) x y z)) ≤
        G D t + G (flip D t) t) :
    energy P ≤ 8 * B := by
  let G (x y : W n) := Classical.choose (h x y)
  have hG (x y : W n) := Classical.choose_spec (h x y)
  have hg : ∀ x y D t, 0 ≤ G x y D t := fun x y => (hG x y).1
  have step (t : Fin n) :
      avg (fun D => ∑ z, tri (law P (pin D t true) D t false false z)
                             (law P (pin D t false) D t false false z)) ≤
      8 * avg (fun D => gatedCost G D t) := by
    refine (avg_mono (edge_bound P hp G (fun x y => (hG x y).2.2) t)).trans ?_
    simp_rw [avg_add]
    linarith only [endpoint G hg t true, endpoint G hg t false]
  refine (Finset.sum_le_sum (s := Finset.univ) fun t _ => step t).trans ?_
  rw [← Finset.mul_sum, ← avg_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have cost (D : W n) : ∑ t, gatedCost G D t ≤ B := by
    unfold gatedCost
    rw [← avg_sum]
    have row (X : W n) : ∑ t, avg (fun Y => G (gate D X) (gate (rev D) Y) D t) ≤ B := by
      rw [← avg_sum]
      exact (avg_mono (fun Y => (hG (gate D X) (gate (rev D) Y)).2.1 D)).trans
        (le_of_eq (avg_const B))
    exact (avg_mono row).trans (le_of_eq (avg_const B))
  exact (avg_mono cost).trans (le_of_eq (avg_const B))

end UAM
