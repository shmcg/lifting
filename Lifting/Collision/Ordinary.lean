module

public import Lifting.Collision.WitnessCount
public import Lifting.Collision.Binomial
public import Lifting.Collision.Factor
public import Lifting.Collision.Occupancy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Ordinary PSD rank of the shifted witness count

The size bound is explicit and polynomial in N for each fixed k. Witnesses
are counted without their ordering. All shifts up through 1/(k+1) work.
-/
@[expose] public section
namespace Collision
open Finset
noncomputable section

def rankBound (k N : ℕ) : ℕ :=
  let m := (k*N+1)*N^15 + 1
  N*(k*(m*m^k))+1

def shifted (k ℓ : ℕ) (ε : ℝ) (x y : Raw (k*2^ℓ+1) ℓ) :=
  ((witnesses k x y).card : ℝ) - ε

private theorem occupancy_sum (k ℓ : ℕ) (x y : Raw (k*2^ℓ+1) ℓ) :
    ∑ h, (((k:ℝ)+1) * ((occupancy x y h).choose (k+1) : ℝ) -
          ((occupancy x y h : ℝ)-k)) =
        ((k:ℝ)+1) * ((witnesses k x y).card : ℝ) - 1 := by
  have hw : (witnesses k x y).card = ∑ h, (occupancy x y h).choose (k+1) :=
    count_by_hole k x y
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
    sum_occupancy, hw, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

/-- The polynomial-size PSD certificate for the same witness-count matrix. -/
theorem ordinary_psd (k ℓ : ℕ) (hk : 0 < k) {ε : ℝ} (he : ε ≤ 1/((k:ℝ)+1)) :
    PSD (shifted k ℓ ε) (rankBound k (2^ℓ)) := by
  let n := k * 2^ℓ + 1
  let m := n * (2^ℓ)^15 + 1
  obtain ⟨c,hc,hid⟩ := occupancy_identity k hk
  let W (h : Fin ℓ → Bool) (r : Fin k) (x y : Raw n ℓ) :=
    c r * ((occupancy x y h : ℝ)-k)^2 * ((occupancy x y h).choose r.val : ℝ)
  have hp (h) (r) : PSD (W h r) (m * m^k) := by
    have hq := (PSD.const (hc r)).mul (occupancy_square (n := n) h k)
    rw [one_mul] at hq
    exact hq.mul (occupancy_choose h r.isLt.le)
  let F (h : Fin ℓ → Bool) (x y : Raw n ℓ) := ∑ r, W h r x y
  have hf (h) : PSD (F h) (k * (m*m^k)) := by
    simpa only [Fintype.card_fin] using PSD.sum (W h) (hp h)
  have hs := PSD.sum F hf
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hs
  have hpos : 0 < (k:ℝ)+1 := by positivity
  have h := ((PSD.const (one_div_pos.mpr hpos).le).mul hs).add
    (PSD.const (sub_nonneg.mpr he))
  rw [one_mul] at h
  have heq : shifted k ℓ ε = (fun x y : Raw n ℓ =>
      1 / ((k:ℝ)+1) * (∑ j, F j x y) + (1/((k:ℝ)+1) - ε)) := by
    funext x y
    have hid' (j) : F j x y = ((k:ℝ)+1) * ((occupancy x y j).choose (k+1) : ℝ) -
        ((occupancy x y j : ℝ)-k) := (hid _).symm
    simp only [hid', occupancy_sum, shifted]
    field_simp
    ring
  rw [heq]
  exact h

end
end Collision
