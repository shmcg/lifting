/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import Lifting.Hierarchy.Growth
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# The leading constant after merging the block tests

The extra fan-in from using up to $(p+1)^2$ blocks costs at most
$\lceil\log_2((p+1)^2)\rceil$. Its contribution can be absorbed in the slack
of any strict rational bound on the leading constant.
-/

public section

namespace Cslib.Communication.Hierarchy

private theorem square_le_pow_two (n : ℕ) (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h : 4 * n ≤ n^2 := by simpa only [pow_two] using Nat.mul_le_mul_right n hn
    rw [Nat.pow_succ 2 n]
    have he : (n + 1)^2 = n^2 + 2 * n + 1 := by ring
    omega

/-- The additive overhead is smaller than any fixed fraction of the main cost. -/
private theorem clog_square_small (r q : ℕ) (hq : 2^(2*r + 4) < q) :
    r * Nat.clog 2 (q^2) ≤ q := by
  let n := Nat.clog 2 q
  have hn : 2*r + 4 < n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hq
  have hlog : Nat.clog 2 (q^2) ≤ n * 2 := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) q) _
  calc
    r * Nat.clog 2 (q^2) ≤ r * (n * 2) := Nat.mul_le_mul_left _ hlog
    _ = 2*r*n := by ring
    _ ≤ (n-2)*n := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (n-1)^2 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ n)
      rw [hm, Nat.add_sub_cancel_left, show 2 + m - 1 = m + 1 by omega]
      rw [show (m + 1)^2 = m * (2 + m) + 1 by ring]
      omega
    _ ≤ 2^(n-1) := square_le_pow_two _ (by omega)
    _ ≤ q := (Nat.pow_lt_of_lt_clog (by change n-1 < n; omega)).le

private theorem pow_overhead (q u j : ℕ) (hu : u ≤ q) :
    (q + u)^(j+1) ≤ q^(j+1) + 2^(j+1) * u * q^j := by
  induction j with
  | zero => simp; omega
  | succ j ih =>
    calc
      (q + u)^(j+1+1) = (q + u)^(j+1) * q + (q + u)^(j+1) * u := by ring
      _ ≤ (q^(j+1) + 2^(j+1) * u * q^j) * q + (2*q)^(j+1) * u :=
        Nat.add_le_add (Nat.mul_le_mul_right q ih)
          (Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by omega) _))
      _ = q^(j+1+1) + 2^(j+1+1) * u * q^(j+1) := by ring

private theorem absorb_overhead (B d q u : ℕ) (hd : 0 < d)
    (hu : (B+1) * 2^d * u ≤ q) :
    (B+1) * (q+u)^d ≤ (B+2) * q^d := by
  have huq : u ≤ q := (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (by omega) (Nat.pow_pos (by decide : 0 < 2)))).trans hu
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  calc
    (B+1) * (q+u)^(j+1) ≤ (B+1) * (q^(j+1) + 2^(j+1) * u * q^j) :=
      Nat.mul_le_mul_left _ (pow_overhead q u j huq)
    _ = (B+1) * q^(j+1) + ((B+1) * 2^(j+1) * u) * q^j := by ring
    _ ≤ (B+1) * q^(j+1) + q * q^j :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _
    _ = (B+2) * q^(j+1) := by ring

/-- The sharp growth theorem with the logarithmic cost of merging the block tests.
The ratio $b/a$ can be any positive rational below $(d-1)^{d-1}/d^d$. -/
theorem growth_clog (p D : ℕ → ℕ) (d C : ℕ) (hd : 2 ≤ d) (hC : 1 ≤ C)
    (hlower : ∀ m, 16 ≤ m → m ≤ C * (p m + 1)^d)
    (hstep : ∀ m, 16 ≤ m → ∀ s, 1 ≤ s → s ≤ (p m + 1)^2 → p (s*m) ≤ s + D m)
    (a b : ℕ) (hb : 0 < b) (hab : b * d^d < a * (d-1)^(d-1)) :
    ∀ N : ℕ, ∃ m ≥ N, b * (p m + Nat.clog 2 ((p m+1)^2))^d ≤ a * (D m)^(d-1) := by
  intro N
  let B := b * d^d
  let R := (B + 1) * 2^d
  let T := 2^(2*R + 4)
  have hslack : ((B+2)*b) * d^d < ((B+1)*a) * (d-1)^(d-1) := by
    rw [Nat.mul_assoc, Nat.mul_assoc (B+1)]
    have he : (B + 2) * B + 1 = (B + 1) * (B + 1) := by ring
    exact (Nat.lt_succ_self ((B+2)*B)).trans_le
      (he.le.trans (Nat.mul_le_mul_left _ hab))
  obtain ⟨m, hm, hhard⟩ := growth_sharp p D d C hd hC hlower hstep
    ((B+1)*a) ((B+2)*b) (Nat.mul_pos (by omega) hb) hslack (N + 16 + C * T^d + 1)
  have hq : T < p m + 1 := by
    by_contra! hsmall
    have hbound := (hlower m (by omega)).trans
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hsmall d))
    omega
  let u := Nat.clog 2 ((p m + 1)^2)
  have hsmall : R * u ≤ p m + 1 := clog_square_small R _ hq
  refine ⟨m, by omega, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < B+1)
  calc
    (B+1) * (b * (p m + u)^d) ≤ (B+1) * (b * (p m + 1 + u)^d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = b * ((B+1) * (p m + 1 + u)^d) := by ring
    _ ≤ b * ((B+2) * (p m + 1)^d) :=
      Nat.mul_le_mul_left _ (absorb_overhead B d _ u (by omega) hsmall)
    _ = (B+2) * b * (p m + 1)^d := by ring
    _ ≤ (B+1) * a * (D m)^(d-1) := hhard
    _ = (B+1) * (a * (D m)^(d-1)) := by ring

end Cslib.Communication.Hierarchy
