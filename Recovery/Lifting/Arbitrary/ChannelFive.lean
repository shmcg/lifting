import Lifting.Arbitrary.Basic

/-! An unbalanced example. The false fiber is a cycle on ten vertices
and the true fiber is its bipartite complement. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Arbitrary

def five : Gadget (Fin 5) (Fin 5) where
  g x y := if y = x ∨ y = x + 1 then false else true
  onto := by decide

namespace Five

private def entry (b : Bool) (x y : Fin 5) : ℕ := if five.g x y = b then 1 else 0
private def deg (b : Bool) : ℕ := if b then 3 else 2

private lemma entry_eq (b : Bool) (x y : Fin 5) : five.edge b x y = ↑(entry b x y) := by
  simp [entry, Gadget.edge]

private lemma row_sum : ∀ (b : Bool) (x : Fin 5),
    entry b x 0 + entry b x 1 + entry b x 2 + entry b x 3 + entry b x 4 = deg b := by
  decide

private lemma col_sum : ∀ (b : Bool) (y : Fin 5),
    entry b 0 y + entry b 1 y + entry b 2 y + entry b 3 y + entry b 4 y = deg b := by
  decide

private lemma row (b : Bool) (x : Fin 5) : (𝔼 y, five.edge b x y) = (deg b : ℝ)/5 := by
  rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_five, Fintype.card_fin]
  simp only [entry_eq, ← Nat.cast_add, row_sum, Nat.cast_ofNat]

private lemma col (b : Bool) (y : Fin 5) : (𝔼 x, five.edge b x y) = (deg b : ℝ)/5 := by
  rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_five, Fintype.card_fin]
  simp only [entry_eq, ← Nat.cast_add, col_sum, Nat.cast_ofNat]

private lemma freq (b : Bool) : five.freq b = (deg b : ℝ)/5 := by
  simp only [Gadget.freq, row, Fintype.expect_const]

lemma regular : Regular five where
  row b x := by
    simp only [Gadget.dens, ← expect_div, row, ← freq]
    exact div_self (five.freq_pos b).ne'
  col b y := by
    simp only [Gadget.dens, ← expect_div, col, ← freq]
    exact div_self (five.freq_pos b).ne'

private lemma right : ∀ (b : Bool) y, ∃ z, five.g z y = b := by decide

set_option maxHeartbeats 1500000 in
private lemma left : ∀ (b : Bool) x z, ∃ i s t, five.g x s = b ∧ five.g i s = b ∧
    five.g i t = b ∧ five.g z t = b := by decide

lemma connected (b : Bool) : Connected five b := by
  intro u v he x y
  obtain ⟨z,hz⟩ := right b y
  obtain ⟨i,s,t,hxs,his,hit,hzt⟩ := left b x z
  exact (he x s hxs).trans ((he i s his).symm.trans
    ((he i t hit).trans ((he z t hzt).symm.trans (he z y hz))))
end Five

theorem five_bias : five.freq false = 2/5 := by
  rw [Five.freq]
  norm_num [Five.deg]

theorem five_good : Good five := ⟨Five.regular, Five.connected⟩

end Arbitrary
