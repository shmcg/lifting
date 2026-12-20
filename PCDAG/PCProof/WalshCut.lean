import PCProof.PotentialWalsh
import PCProof.WalshTransform

/-!
# Expansion from the Walsh inequality

Parseval on the indicator of S separates the zero mode from all nonzero modes.
The energy along each directed arc counts exactly its crossing indicator.
-/
namespace PCL.Walsh

open Finset

private theorem gap_card {n s c : ℕ} (hn : 0 < n)
    (hs : n ≤ 3*s) (hs' : 3*s ≤ 2*n)
    (h : (n : ℚ)*s - (s : ℚ)^2 ≤ 6 * (n * (c : ℚ))) :
    n ≤ 54*c := by
  have h1 : (n : ℚ) ≤ 3*s := by exact_mod_cast hs
  have h2 : 3*(s : ℚ) ≤ 2*n := by exact_mod_cast hs'
  have h3 : (n : ℚ) ≤ 3*(n - (s : ℚ)) := by linarith
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have h4 := mul_le_mul h1 h3 hn'.le (by linarith)
  have h5 : (n : ℚ) ≤ 54*c := by
    apply le_of_mul_le_mul_left _ hn'
    linarith
  exact_mod_cast h5

theorem expansion (n : ℕ)
    (hgap : ∀ f : V n → ℚ, (∑ w : V n, if w = 0 then 0 else walsh f w ^ 2) ≤
       6 * ∑ a : Act, ∑ w : V n, (walsh (fun x => f x - f (move a x)) w)^2)
    (S : Finset (V n)) (hS : Fintype.card (V n) ≤ 3*S.card)
    (hS' : 3*S.card ≤ 2*Fintype.card (V n)) :
    Fintype.card (V n) ≤ 54 * (Finset.univ.filter (fun p : Act × V n =>
      ¬ (p.2 ∈ S ↔ move p.1 p.2 ∈ S))).card := by
  let f : V n → ℚ := fun x => if x ∈ S then 1 else 0
  have hw : walsh f 0 = S.card := by
    simp [walsh, pair, dot, TS.sign, f]
  have hf : ∑ x, f x^2 = (S.card : ℚ) := by
    simp [f, ite_pow]
  have h0 : (∑ w : V n, if w = 0 then 0 else walsh f w ^ 2) =
      (Fintype.card (V n) : ℚ)*S.card - (S.card : ℚ)^2 := by
    have hsub : ∀ w : V n, (if w = 0 then 0 else walsh f w ^ 2) =
        walsh f w ^ 2 - (if w = 0 then walsh f 0 ^ 2 else 0) := by
      intro w
      by_cases h : w = 0 <;> simp [h]
    simp_rw [hsub]
    rw [sum_sub_distrib, parseval, hf, hw]
    simp
  have hE : (∑ a : Act, ∑ x : V n, (f x - f (move a x))^2) =
      ((Finset.univ.filter (fun p : Act × V n => ¬ (p.2 ∈ S ↔ move p.1 p.2 ∈ S))).card : ℚ) := by
    conv_rhs => rw [← Finset.sum_boole, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ S <;> by_cases hy : move a x ∈ S <;> simp [f,hx,hy]
  have h := hgap f
  rw [h0] at h
  simp_rw [parseval] at h
  rw [← mul_sum, hE] at h
  exact gap_card Fintype.card_pos hS hS' h

end PCL.Walsh
