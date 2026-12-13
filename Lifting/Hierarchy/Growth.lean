/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

/-!
# Growth under blocking

The inner product lower bound forces a gap between the Σₖ and Πₖ costs of the block problem.
All estimates use natural powers, so the proof does not need logarithms or limits.
-/

public section

namespace Cslib.Communication.Hierarchy

/-- An elementary bound for the rounding error when the block count is integral. -/
private theorem pow_round (s d : ℕ) (hs : 1 ≤ s) :
    (s + 1)^(d + 1) ≤ s^(d + 1) + 2^(d + 1) * s^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      (s + 1)^(d + 1 + 1) = (s + 1)^(d + 1) * s + (s + 1)^(d + 1) := by ring
      _ ≤ (s^(d + 1) + 2^(d + 1) * s^d) * s + (2 * s)^(d + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_right s ih) (Nat.pow_le_pow_left (by omega) _)
      _ = s^(d + 1 + 1) + 2^(d + 1 + 1) * s^(d + 1) := by ring

/-- For sufficiently many blocks, the loss from rounding leaves a strict contraction. -/
private theorem round_contract (B d s : ℕ) (hB : 0 < B) (hd : 0 < d)
    (hs : (B + 2) * B * 2^d ≤ s) :
    (B + 2) * B * (s + 1)^d ≤ (B + 1) * (B + 1) * s^d := by
  have hpos : 0 < s := (Nat.mul_pos (Nat.mul_pos (by omega) hB)
    (Nat.pow_pos (by decide : 0 < 2))).trans_le hs
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  calc
    (B + 2) * B * (s + 1)^(j + 1) ≤
        (B + 2) * B * (s^(j + 1) + 2^(j + 1) * s^j) :=
      Nat.mul_le_mul_left _ (pow_round s j hpos)
    _ = (B + 2) * B * s^(j + 1) + ((B + 2) * B * 2^(j + 1)) * s^j := by ring
    _ ≤ (B + 2) * B * s^(j + 1) + s * s^j :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _
    _ = (B + 1) * (B + 1) * s^(j + 1) := by ring

/-- A fixed contraction of the normalized cost cannot hold above any threshold.
In fact, induction would then improve the lower bound by an unbounded factor,
without changing the threshold. -/
private theorem no_contraction (q : ℕ → ℕ) (d C M A : ℕ)
    (hM : 0 < M) (hA : 0 < A) (hlower : ∀ m ≥ M, m ≤ C * (q m)^d)
    (hstep : ∀ m ≥ M, ∃ s : ℕ, 0 < s ∧ (A + 1) * (q (s * m))^d ≤ A * s * (q m)^d) :
    False := by
  have hamp (j : ℕ) : ∀ m ≥ M, (A + j) * m ≤ A * C * (q m)^d := by
    induction j with
    | zero =>
      intro m hm
      rw [Nat.add_zero, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (hlower m hm)
    | succ j ih =>
      intro m hm
      obtain ⟨s, hs, h⟩ := hstep m hm
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hA hs)
      calc
        A * s * ((A + (j + 1)) * m) ≤ A * s * ((A + (j + 1)) * m) + j * s * m :=
          Nat.le_add_right _ _
        _ = (A + 1) * ((A + j) * (s * m)) := by ring
        _ ≤ (A + 1) * (A * C * (q (s * m))^d) :=
          Nat.mul_le_mul_left _ (ih _ (hm.trans (Nat.le_mul_of_pos_left _ hs)))
        _ = A * C * ((A + 1) * (q (s * m))^d) := by ring
        _ ≤ A * C * (A * s * (q m)^d) := Nat.mul_le_mul_left _ h
        _ = A * s * (A * C * (q m)^d) := by ring
  let j := A * C * (q M)^d
  have h : A + j ≤ j := (Nat.le_mul_of_pos_right _ hM).trans (hamp j M (by omega))
  omega

/-- The power-law gap with every rational constant below the threshold
$((d-1)^{d-1}/d^d)^{1/(d-1)}$, expressed after taking $(d-1)$st powers. -/
theorem growth_sharp (p D : ℕ → ℕ) (d C : ℕ) (hd : 2 ≤ d) (_hC : 1 ≤ C)
    (hlower : ∀ m, 16 ≤ m → m ≤ C * (p m + 1)^d)
    (hstep : ∀ m, 16 ≤ m → ∀ s, 1 ≤ s → s ≤ (p m + 1)^2 → p (s*m) ≤ s + D m)
    (a b : ℕ) (hb : 0 < b) (hab : b * d^d < a * (d-1)^(d-1)) :
    ∀ N : ℕ, ∃ m ≥ N, b * (p m + 1)^d ≤ a * (D m)^(d-1) := by
  intro N
  by_contra h
  let B := b * d^d
  let R := (B + 2) * B * 2^d
  let M := N + 16 + C * (R * (d-1) + 1)^d
  have hM : 16 ≤ M := by unfold M; omega
  have hB : 0 < B := Nat.mul_pos hb (Nat.pow_pos (by omega))
  have hR : 0 < R := Nat.mul_pos (Nat.mul_pos (by omega) hB) (Nat.pow_pos (by decide))
  have hba : b ≤ a := by
    have hp : (d-1)^(d-1) ≤ d^d :=
      (Nat.pow_le_pow_left (by omega : d-1 ≤ d) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    exact (Nat.lt_of_mul_lt_mul_right (hab.trans_le (Nat.mul_le_mul_left a hp))).le
  apply no_contraction (fun m => p m + 1) d C M (B+1) (by omega) (by omega)
    (fun m hm => hlower m (hM.trans hm))
  intro m hm
  have hbase := hM.trans hm
  have hsmall : a * (D m)^(d-1) < b * (p m + 1)^d :=
    Nat.lt_of_not_ge fun hn => h ⟨m, by unfold M at hm; omega, hn⟩
  -- Choose the near-optimal ratio of blocks to the cost of testing their answers.
  let s := D m / (d-1)
  have hlarge : R ≤ s := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < d-1)).mpr
    have hone := hstep m hbase 1 (by decide) (Nat.pow_pos (by omega))
    rw [one_mul] at hone
    by_contra hlt
    have hbound := (hlower m hbase).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_left (show p m + 1 ≤ R * (d-1) + 1 by omega) d))
    unfold M at hm
    omega
  have hsize : s ≤ (p m + 1)^2 := by
    apply (Nat.div_le_self _ _).trans
    apply (Nat.pow_le_pow_iff_left (n := d-1) (by omega)).mp
    rw [← Nat.pow_mul]
    apply Nat.le_of_mul_le_mul_left _ hb
    exact (Nat.mul_le_mul_right _ hba).trans (hsmall.le.trans
      (Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by omega) (by omega))))
  have hcost : p (s*m) + 1 ≤ d * (s + 1) := by
    have hs := hstep m hbase s (hR.trans_le hlarge) hsize
    have hdiv : D m < (d-1) * (s+1) := Nat.lt_mul_div_succ _ (by omega)
    calc
      p (s*m) + 1 ≤ (d-1) * (s+1) + 1 * (s+1) := by omega
      _ = d * (s+1) := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  refine ⟨s, hR.trans_le hlarge, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ hb
  calc
    b * ((B + 1 + 1) * (p (s*m) + 1)^d)
        ≤ b * ((B + 1 + 1) * (d * (s+1))^d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcost _))
    _ = (B+2) * B * (s + 1)^d := by
      rw [Nat.mul_pow]
      unfold B
      ring
    _ ≤ (B+1) * (B+1) * s^d := round_contract B d s hB (by omega) hlarge
    _ ≤ (B+1) * (a * (d-1)^(d-1)) * s^d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hab)
    _ = (B+1) * s * (a * ((d-1) * s)^(d-1)) := by
      have he : s^d = s^(d-1) * s := by
        rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      rw [Nat.mul_pow, he]
      ring
    _ ≤ (B+1) * s * (a * (D m)^(d-1)) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_div_le _ _) _))
    _ ≤ (B+1) * s * (b * (p m + 1)^d) := Nat.mul_le_mul_left _ hsmall.le
    _ = b * ((B+1) * s * (p m + 1)^d) := by ring

/-- The power-law gap with an unspecified positive constant. -/
theorem growth (p D : ℕ → ℕ) (d C : ℕ) (hd : 2 ≤ d) (hC : 1 ≤ C)
    (hlower : ∀ m, 16 ≤ m → m ≤ C * (p m + 1)^d)
    (hstep : ∀ m, 16 ≤ m → ∀ s, 1 ≤ s → s ≤ (p m + 1)^2 → p (s*m) ≤ s + D m) :
    ∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, ∃ m ≥ N, (p m + 1)^d ≤ K * (D m)^(d-1) := by
  refine ⟨d^d + 1, by omega, ?_⟩
  have hp : 0 < (d-1)^(d-1) := Nat.pow_pos (by omega)
  have h := growth_sharp p D d C hd hC hlower hstep (d^d + 1) 1 (by decide) (by
    rw [one_mul]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ hp))
  simpa only [one_mul] using h

end Cslib.Communication.Hierarchy
