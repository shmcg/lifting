module

public import Lifting.Collision.Factor
public import Lifting.Collision.Word
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # PSD costs for occupancy polynomials

Each hit is determined by one of Alice's word inputs together with Bob's
input. A simultaneous hit of a fixed subset uses the Cartesian product of
the corresponding word alphabets. -/

@[expose] public section
namespace Collision
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Number of pigeons in hole `h`. -/
def occupancy {n ℓ : ℕ} (x y : Raw n ℓ) (h : Fin ℓ → Bool) : ℕ :=
  (univ.filter fun i => z x y i = h).card

theorem sum_occupancy {n ℓ : ℕ} (x y : Raw n ℓ) :
    (∑ h, occupancy x y h) = n := by
  simp only [occupancy, card_filter]
  rw [sum_comm]
  simp

namespace Occupancy
variable {n ℓ : ℕ}

private abbrev Letter (ℓ : ℕ) := Fin ℓ → Symbol

private theorem card_letter (ℓ : ℕ) : Fintype.card (Letter ℓ) = (2^ℓ)^15 := by
  simp only [Letter, Symbol, Cslib.BitString, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_bool]
  rw [← pow_mul, Nat.mul_comm ℓ, pow_mul]
  norm_num

private def word (u v : Letter ℓ) : Fin ℓ → Bool :=
  fun j => Cslib.Communication.Conical.maskedIP (u j) (v j)

private abbrev Slot (n ℓ : ℕ) := (Fin n × Letter ℓ) ⊕ Unit

private def alice (x : Raw n ℓ) : Slot n ℓ → ℝ
  | .inl (i,u) => if x i = u then 1 else 0
  | .inr _ => 1

private def bob (h : Fin ℓ → Bool) (k : ℕ) (y : Raw n ℓ) : Slot n ℓ → ℝ
  | .inl (i,u) => if word u (y i) = h then 1 else 0
  | .inr _ => -(k : ℝ)

private theorem centered (h : Fin ℓ → Bool) (k : ℕ) (x y : Raw n ℓ) :
    (∑ j, alice x j * bob h k y j) = (occupancy x y h : ℝ) - k := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique (ι := Unit)]
  simp only [alice,bob,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq,sub_eq_add_neg]
  change (∑ i, if z x y i = h then (1:ℝ) else 0) + -(k : ℝ) = _
  rw [sum_boole]
  rfl

private def left (S : Finset (Fin n)) (x : Raw n ℓ) (w : ↥S → Letter ℓ) : ℝ :=
  if (fun i : ↥S => x i) = w then 1 else 0

private def right (h : Fin ℓ → Bool) (S : Finset (Fin n)) (y : Raw n ℓ)
    (w : ↥S → Letter ℓ) : ℝ :=
  if ∀ i : ↥S, word (w i) (y i) = h then 1 else 0

private def hit (h : Fin ℓ → Bool) (S : Finset (Fin n)) (x y : Raw n ℓ) : ℝ :=
  if ∀ i : ↥S, z x y i = h then 1 else 0

private theorem hit_eq_square (h : Fin ℓ → Bool) (S : Finset (Fin n)) (x y : Raw n ℓ) :
    hit h S x y = (∑ w, left S x w * right h S y w)^2 := by
  simp only [left,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]
  change hit h S x y = (hit h S x y)^2
  unfold hit
  split <;> simp

private theorem choose_eq_sum (h : Fin ℓ → Bool) (r : ℕ) (x y : Raw n ℓ) :
    ((occupancy x y h).choose r : ℝ) =
     ∑ S : ↥((univ : Finset (Fin n)).powersetCard r), hit h S.val x y := by
  let I := (univ : Finset (Fin n)).powersetCard r
  let A := univ.filter fun i => z x y i = h
  have he : I.filter (fun (S : Finset (Fin n)) => ∀ i : ↥S, z x y i = h) = A.powersetCard r := by
    ext S
    rw [mem_filter, mem_powersetCard, mem_powersetCard]
    constructor
    · rintro ⟨⟨_,hc⟩,hs⟩
      exact ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,hs ⟨i,hi⟩⟩,hc⟩
    · rintro ⟨hs,hc⟩
      exact ⟨⟨subset_univ _,hc⟩,fun i => (mem_filter.mp (hs i.property)).2⟩
  have hsum := sum_attach I (fun S => hit h S x y)
  rw [attach_eq_univ] at hsum
  rw [hsum]
  unfold hit
  rw [sum_boole,he,card_powersetCard]
  rfl

end Occupancy

open Occupancy in
/-- Subtracting the center uses one extra real coordinate before squaring. -/
theorem occupancy_square {n ℓ : ℕ} (h : Fin ℓ → Bool) (k : ℕ) :
    PSD (fun x y : Raw n ℓ => ((occupancy x y h : ℝ) - k)^2)
      (n * (2^ℓ)^15 + 1) := by
  have hp := PSD.square (alice (n := n) (ℓ := ℓ)) (bob h k)
  simp only [centered, Slot, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, card_letter] at hp
  exact hp

open Occupancy in
/-- A binomial coefficient counts subsets all of whose elements hit the hole.
For each subset, use one coordinate per possible tuple of Alice's word inputs. -/
theorem occupancy_choose {n ℓ k r : ℕ} (h : Fin ℓ → Bool) (hr : r ≤ k) :
    PSD (fun x y : Raw n ℓ => ((occupancy x y h).choose r : ℝ))
      ((n * (2^ℓ)^15 + 1)^k) := by
  let I := (univ : Finset (Fin n)).powersetCard r
  have hp (S : ↥I) : PSD (hit h S.val) (((2^ℓ)^15)^r) := by
    have hs : S.val.card = r := (mem_powersetCard.mp S.property).2
    have H := PSD.square (left S.val) (right h S.val)
    rw [Fintype.card_fun, Fintype.card_coe, card_letter, hs] at H
    have hEq : hit h S.val = _ := funext fun x => funext fun y => hit_eq_square h S.val x y
    rw [hEq]
    exact H
  have hEq : (fun x y : Raw n ℓ => ((occupancy x y h).choose r : ℝ)) =
      (fun x y : Raw n ℓ => ∑ S : ↥I, hit h S.val x y) :=
    funext fun x => funext fun y => choose_eq_sum h r x y
  rw [hEq]
  refine (PSD.sum (fun S : ↥I => hit h S.val) hp).mono ?_
  rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
  refine (Nat.mul_le_mul_right _ (Nat.choose_le_pow n r)).trans ?_
  rw [← mul_pow]
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) hr)

end
end Collision
