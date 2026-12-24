module

public import Lifting.Collision.Rect
public import Mathlib.Tactic.Positivity

/-!
# Charging bad rows and protocol errors

There are two error terms. The first accounts for the size of the protocol on
good rows. The second charges bad rows only once, before the protocol runs.
-/

@[expose] public section

namespace Collision
open Finset

private lemma size_pow {s a : ℕ} (hs : s ≤ 2^a) (k : ℕ) :
    s + k ≤ 2^(a+k) := by
  calc
    _ ≤ 2^a * 1 + 2^a * k := by
      rw [mul_one]
      exact Nat.add_le_add hs (Nat.le_mul_of_pos_left _ (by positivity))
    _ = 2^a * (k+1) := by ring
    _ ≤ 2^a * 2^k := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    _ = _ := (pow_add _ _ _).symm

private lemma coefficient {s a H D h d k m : ℕ} (hs : s ≤ 2^a) (hH : H ≤ 2^h) (hD : D ≤ 2^d) :
    (H+1)^m * (D+1) * (s+k+1) ≤ 2 ^ ((h+1)*m+(d+1)+(a+k+2)) := by
  rw [pow_add, pow_add, pow_mul]
  refine Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left (size_pow hH 1) _) (size_pow hD 1)) ?_
  rw [Nat.add_assoc s k 1]
  exact (size_pow hs (k+1)).trans (Nat.pow_le_pow_right (by decide) (by omega))

private lemma dyadic_error {s b m N : ℕ} (hs : s ≤ 2^b) (hm : b+m ≤ N) :
    (s : ℝ) * (1/(2:ℝ)^N) ≤ 1/(2:ℝ)^m := by
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h : s * 2^m ≤ 2^N := by
    apply (Nat.mul_le_mul_right _ hs).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hm
  exact_mod_cast h

private lemma bad_density {s n u : ℕ} (hn : 0 < n) (hs : s * 2^(2*u) ≤ n) :
    Real.sqrt ((s : ℝ) / n) ≤ 1 / (2:ℝ)^u := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [one_div_pow, ← pow_mul, mul_comm u 2, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  exact_mod_cast hs

private lemma split_bad {X : Type} [Fintype X] [DecidableEq X]
    (A B bad : Finset X) :
    rect A B = rect (A ∩ (univ \ bad)) B + rect (A ∩ bad) B := by
  funext x y
  by_cases hx : x ∈ bad <;> simp [rect, hx]

/-- Good rows incur only the protocol error. The bad rows are small under
the square-root estimate and a single additional dyadic term pays for them. -/
theorem combine {X I : Type} [Fintype X] [Fintype I] [DecidableEq X]
    {k a H D h d N : ℕ} (hk : 2 ≤ k) (ha : 0 < a) (hI : Fintype.card I ≤ 2^a)
    (hH : H ≤ 2^h) (hD : D ≤ 2^d)
    (hnum : (h+1)*(2*k*(a+1)+1) + (d+1) + (a+k+2) + (a+2) ≤ N)
    (L : (X → X → ℝ) →ₗ[ℝ] ℝ) (h1 : L (fun _ _ => 1) = 1)
    (hL : ∀ A B, |L (rect A B)| ≤ Real.sqrt ((A.card : ℝ) / Fintype.card X))
    (A B : I → Finset X) (bad : Finset X) (hb : bad.card * 2^(2*((k+4)*a)) ≤ Fintype.card X)
    (hgood : (∑ i, L (rect (A i ∩ (univ \ bad)) (B i))) ≤
      ((k:ℝ)-1)*L (rect (univ \ bad) univ) +
      ((H:ℝ)+1)^(2*k*(a+1)+1)*((D:ℝ)+1)*((Fintype.card I:ℝ)+k+1)*(1/(2:ℝ)^N)) :
    (∑ i, L (rect (A i) (B i))) ≤ (k:ℝ) - 1 + 1 / (2:ℝ)^(a+1) := by
  have hx : 0 < Fintype.card X := by
    by_contra hx
    have hz : (fun _ _ : X => (1 : ℝ)) = 0 := by
      funext x
      exact (hx (Fintype.card_pos_iff.mpr ⟨x⟩)).elim
    rw [hz, map_zero] at h1
    exact zero_ne_one h1
  let u := (k+4)*a
  let δ := 1 / (2:ℝ)^u
  have hbad (S T : Finset X) (hS : S ⊆ bad) : |L (rect S T)| ≤ δ := by
    apply (hL S T).trans
    exact bad_density hx ((Nat.mul_le_mul_right _ (card_le_card hS)).trans hb)
  have hi (i : I) : L (rect (A i) (B i)) ≤
      L (rect (A i ∩ (univ \ bad)) (B i)) + δ := by
    rw [split_bad (A i) (B i) bad, map_add]
    exact add_le_add_right ((le_abs_self _).trans (hbad _ _ inter_subset_right)) _
  have hsum := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hsplit : L (rect (univ \ bad) univ) + L (rect bad univ) = 1 := by
    have hfull : rect (univ : Finset X) univ = (fun _ _ : X => (1:ℝ)) := by
      funext x y
      simp [rect]
    have h := split_bad (univ : Finset X) univ bad
    rw [hfull, univ_inter, univ_inter] at h
    rw [← map_add, ← h, h1]
  have hbL : L (rect (univ \ bad) univ) ≤ 1 + δ := by
    linarith [abs_le.mp (hbad bad univ (by rfl))]
  have hmass := mul_le_mul_of_nonneg_left hbL
    (show 0 ≤ (k:ℝ)-1 by linarith [(show (2 : ℝ) ≤ k by exact_mod_cast hk)])
  have hproto := dyadic_error (coefficient (k := k) (m := 2*k*(a+1)+1) hI hH hD) hnum
  push_cast at hproto
  have hsmall : a+k+(a+2) ≤ u := by unfold u; nlinarith
  have hbaderr := dyadic_error (size_pow hI k) hsmall
  push_cast at hbaderr
  have hdel : 0 ≤ δ := by unfold δ; positivity
  have hhalf : 1/(2:ℝ)^(a+1) = 2*(1/(2:ℝ)^(a+2)) := by
    rw [show a+2 = a+1+1 by omega, pow_succ (2:ℝ) (a+1)]
    field_simp
  change ((Fintype.card I:ℝ)+k)*δ ≤ _ at hbaderr
  linarith

end Collision
