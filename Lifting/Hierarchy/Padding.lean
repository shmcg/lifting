/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.Formula

/-!
# Separations at prescribed powers of log input length
-/

public section

namespace Cslib.Communication.Hierarchy

private theorem square_bound (r : ℕ) (hr : 4 ≤ r) : r * r ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [Nat.succ_mul, Nat.mul_succ, Nat.pow_succ]
    have h := Nat.mul_le_mul_right r hr
    omega

/-- Choosing the logarithm of the target input length itself to be a power of
two avoids real roots. The least suitable power overshoots by a bounded factor. -/
private theorem pad_scale (a C N : ℕ) (ha : 1 ≤ a) :
    ∃ T, ∀ t : ℕ, T ≤ t → ∃ n : ℕ, N ≤ n ∧ t ≤ n ^ a ∧
      n ^ a ≤ 2 ^ a * t ∧ C * (t + 1) ^ C ≤ 2 ^ n := by
  let R := N + 4 + (a * C + 2 * C)
  refine ⟨(2 ^ a) ^ R + 1, ?_⟩
  intro t ht
  let r := Nat.clog (2 ^ a) t
  have hbase : 1 < 2 ^ a := Nat.one_lt_pow (by omega) (by decide)
  have hr : R < r := (Nat.lt_clog_iff_pow_lt hbase).mpr ht
  have hr4 : 4 ≤ r := by unfold R at hr; omega
  have ht1 : 1 < t := by
    have : 0 < (2 ^ a) ^ R := Nat.pow_pos (Nat.two_pow_pos _)
    omega
  have heq : (2 ^ r) ^ a = (2 ^ a) ^ r := by
    rw [← Nat.pow_mul, Nat.mul_comm r a, Nat.pow_mul]
  have hlow : t ≤ (2 ^ r) ^ a := heq ▸ Nat.le_pow_clog hbase t
  refine ⟨2 ^ r, (show N ≤ r by unfold R at hr; omega).trans Nat.lt_two_pow_self.le, hlow, ?_, ?_⟩
  · rw [heq]
    calc
      (2 ^ a) ^ r = 2 ^ a * (2 ^ a) ^ r.pred := by
        rw [← Nat.pow_succ', Nat.succ_pred_eq_of_pos (by omega : 0 < r)]
      _ ≤ 2 ^ a * t := Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self _ ht1).le
  · have hp : t + 1 ≤ 2 ^ (r * a + 1) := by
      rw [Nat.pow_succ, Nat.pow_mul]
      omega
    have hexp : C + (r * a + 1) * C ≤ 2 ^ r := by
      have h1 : a * C + 2 * C ≤ r := by unfold R at hr; omega
      have h2 : 2 * C ≤ r * (2 * C) := Nat.le_mul_of_pos_left _ (by omega)
      calc
        C + (r * a + 1) * C = r * (a * C) + 2 * C := by
          rw [Nat.succ_mul, Nat.mul_assoc]; omega
        _ ≤ r * (a * C + 2 * C) := by rw [Nat.mul_add]; omega
        _ ≤ r * r := Nat.mul_le_mul_left _ h1
        _ ≤ 2 ^ r := square_bound _ hr4
    calc
      C * (t + 1) ^ C ≤ 2 ^ C * (2 ^ (r * a + 1)) ^ C :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp C)
      _ = 2 ^ (C + (r * a + 1) * C) := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 2 ^ (2 ^ r) := Nat.pow_le_pow_right (by decide) hexp

/-- Embed a relation on a smaller alphabet in a longer input with no cost
increase on the easy side and no cost decrease on the hard side. -/
private theorem pad_relation {X : Type} [Fintype X] [Nonempty X]
    {k n t : ℕ} (hcard : Fintype.card X ≤ 2 ^ n)
    (f : X → X → Prop) (hf : P k t f) :
    ∃ g : Word n → Word n → Prop, P k t g ∧ ∀ b, S k b g → S k b f := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card X ≤ Fintype.card (Word n) by
      simpa [Word, Fintype.card_fun] using hcard)
  let q := Function.invFun e
  have hq : ∀ x, q (e x) = x := Function.leftInverse_invFun e.injective
  refine ⟨fun x y => f (q x) (q y), S.pull hf q q, ?_⟩
  intro b hb
  exact (hb.pull e e).congr fun x y => by simp [hq]

/-- Convert a separation on inputs of polynomial length in the cost to a
nonuniform separation at logarithmic budget raised to any positive integer
power `a`. The parameter `n` is the log of the padded input length per player. -/
theorem padding {k d a : ℕ} (hk : 1 ≤ k) (_hd : 2 ≤ d) (ha : 1 ≤ a)
    (h : ∃ C K : ℕ, 0 < C ∧ 0 < K ∧ ∀ T, ∃ t ≥ T, ∃ X : Type, ∃ _ : Fintype X,
      0 < Fintype.card X ∧ Fintype.card X ≤ 2 ^ (C * (t + 1) ^ C) ∧
      ∃ f : X → X → Prop, P k t f ∧ ∀ b, S k b f → t ^ d ≤ K * b ^ (d - 1)) :
    ∃ F : (n : ℕ) → Word (2 ^ n) → Word (2 ^ n) → Prop,
      (∀ n, P k (n ^ a) (F n)) ∧ ∃ K' : ℕ, 0 < K' ∧
      ∀ N, ∃ n ≥ N, ∀ b, S k b (F n) → (n ^ a) ^ d ≤ K' * b ^ (d - 1) := by
  classical
  obtain ⟨C, K, _, hK, hh⟩ := h
  let K' := (2 ^ a) ^ d * K
  let hard := fun n (g : Word (2 ^ n) → Word (2 ^ n) → Prop) =>
    ∀ b, S k b g → (n ^ a) ^ d ≤ K' * b ^ (d - 1)
  have ready (n : ℕ) : ∃ g : Word (2 ^ n) → Word (2 ^ n) → Prop, P k (n ^ a) g ∧
      ((∃ f, P k (n ^ a) f ∧ hard n f) → hard n g) := by
    by_cases hx : ∃ f, P k (n ^ a) f ∧ hard n f
    · obtain ⟨f, hf, hf'⟩ := hx
      exact ⟨f, hf, fun _ => hf'⟩
    · refine ⟨fun _ _ => False, ?_, fun h' => False.elim (hx h')⟩
      have hu : Fintype.card Unit ≤ 2 ^ (n ^ a) := by
        rw [Fintype.card_unit]
        exact Nat.two_pow_pos _
      exact (S.enumerate hk hu (fun _ _ : Unit => ¬ False)).pull (fun _ => ()) (fun _ => ())
  choose F hF pick using ready
  have hK' : 0 < K' := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) hK
  refine ⟨F, hF, K', hK', ?_⟩
  intro N
  obtain ⟨T, hT⟩ := pad_scale a C N ha
  obtain ⟨t, ht, X, inst, hp, hc, f, hf, hl⟩ := hh T
  obtain ⟨n, hn, hlow, hupp, hsize⟩ := hT t ht
  have : Nonempty X := Fintype.card_pos_iff.mp hp
  obtain ⟨g, hg, hg'⟩ := pad_relation
    (hc.trans (Nat.pow_le_pow_right (by decide) hsize)) f hf
  refine ⟨n, hn, pick n ⟨g, S.mono hg hlow, ?_⟩⟩
  intro b hb
  calc
    (n ^ a) ^ d ≤ (2 ^ a * t) ^ d := Nat.pow_le_pow_left hupp d
    _ = (2 ^ a) ^ d * t ^ d := Nat.mul_pow _ _ _
    _ ≤ (2 ^ a) ^ d * (K * b ^ (d - 1)) := Nat.mul_le_mul_left _ (hl b (hg' _ hb))
    _ = K' * b ^ (d - 1) := (Nat.mul_assoc _ _ _).symm

/-- No constant multiple of the original budget suffices at all large lengths. -/
theorem beyond_budget {k d a : ℕ} (hd : 2 ≤ d) (ha : 1 ≤ a)
    {F : (n : ℕ) → Word (2 ^ n) → Word (2 ^ n) → Prop}
    (h : ∃ K : ℕ, 0 < K ∧
      ∀ N, ∃ n ≥ N, ∀ b, S k b (F n) → (n ^ a) ^ d ≤ K * b ^ (d - 1)) :
    ∀ A N : ℕ, ∃ n ≥ N, ¬ S k (A * n ^ a) (F n) := by
  obtain ⟨K, _, hK⟩ := h
  intro A N
  obtain ⟨n, hn, hl⟩ := hK (N + K * A ^ (d - 1) + 1)
  refine ⟨n, by omega, ?_⟩
  intro hs
  have hpos : 0 < (n ^ a) ^ (d - 1) := Nat.pow_pos (Nat.pow_pos (by omega))
  have hu : n ^ a ≤ K * A ^ (d - 1) := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [← Nat.pow_succ', show (d - 1).succ = d by omega]
    simpa only [Nat.mul_pow, Nat.mul_assoc] using hl _ hs
  have := Nat.le_self_pow (by omega : a ≠ 0) n
  omega

end Cslib.Communication.Hierarchy
