import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A potential counting how many times a family may shrink by a fixed fraction.
All the estimates below take place in the natural numbers.
-/

namespace RR

/-- After `d` rounds of retaining a fraction `(d-1)/d`, at most half remains. -/
private theorem half_decay (d : ℕ) (hd : 0 < d) : (d-1)^d * 2 ≤ d^d := by
  have haux (n : ℕ) : (d-1)^n * (d+n) ≤ d^n * d := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : d-1+1 = d := by omega
      have hs : (d-1)*(d+(n+1)) ≤ (d+n)*d := by
        nlinarith [congrArg (fun x => x*(d+n+1)) he]
      rw [pow_succ, pow_succ, mul_assoc]
      calc
        _ ≤ (d-1)^n * ((d+n)*d) := Nat.mul_le_mul_left _ hs
        _ = (d-1)^n * (d+n) * d := (mul_assoc _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ ih
  apply Nat.le_of_mul_le_mul_right _ hd
  rw [mul_assoc, two_mul]
  exact haux d

private theorem decay_below_one (d : ℕ) (hd : 1 < d) {a m : ℕ} (ha : a < 2^m) :
    (d-1)^(d*m) * a < d^(d*m) := by
  rw [pow_mul, pow_mul]
  have hpos : 0 < d - 1 := by omega
  refine (Nat.mul_lt_mul_of_pos_left ha (by positivity)).trans_le ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (half_decay d (by omega)) _

/-- A counter bounded at size `2^m` by `4*β*(m+1)`. Its value decreases
strictly whenever at least a `1/(4*β)` fraction of a nonempty family is lost. -/
theorem decay (β m : ℕ) (hb : 0 < β) :
    ∃ Φ : ℕ → ℕ, Monotone Φ ∧ Φ (2^m) ≤ 4*β*(m+1) ∧
      ∀ a b, 0 < a → 4*β*b + a ≤ 4*β*a → Φ b < Φ a := by
  let d := 4*β
  have hd : 1 < d := by unfold d; omega
  have hex (a : ℕ) : ∃ t : ℕ, (d-1)^t * a < d^t :=
    ⟨d*a, decay_below_one d hd Nat.lt_two_pow_self⟩
  refine ⟨fun a => Nat.find (hex a), ?_, ?_, ?_⟩
  · intro a b hab
    exact Nat.find_min' (hex a) ((Nat.mul_le_mul_left _ hab).trans_lt (Nat.find_spec (hex b)))
  · exact Nat.find_min' (hex (2^m))
      (decay_below_one d hd (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m)))
  · intro a b ha hab
    have hsmall : d*b ≤ (d-1)*a := by
      rw [Nat.sub_mul, one_mul]
      change d*b + a ≤ d*a at hab
      omega
    have hspec := Nat.find_spec (hex a)
    change Nat.find (hex b) < Nat.find (hex a)
    cases he : Nat.find (hex a) with
    | zero =>
      rw [he, pow_zero, pow_zero, one_mul] at hspec
      omega
    | succ n =>
      rw [he, pow_succ, pow_succ] at hspec
      apply Nat.lt_succ_of_le
      apply Nat.find_min' (hex b)
      apply Nat.lt_of_mul_lt_mul_left (a := d)
      calc
        d * ((d-1)^n * b) = (d-1)^n * (d*b) := mul_left_comm _ _ _
        _ ≤ (d-1)^n * ((d-1)*a) := Nat.mul_le_mul_left _ hsmall
        _ = (d-1)^n * (d-1) * a := (mul_assoc _ _ _).symm
        _ < d^n * d := hspec
        _ = d * d^n := mul_comm _ _

end RR
