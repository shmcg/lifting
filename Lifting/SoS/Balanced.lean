/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import Lifting.SoS.Approx
public import Lifting.Conical.BalancedIndex

/-!
# Transferring the sum-of-squares bound to balanced Index

We pair the new addresses by their original address. Each pair of entries
contains an input bit and its complement. The mask selects one of the two.
-/

public section

namespace Cslib.Communication.SoS

open Finset Cslib.BitString Conical

variable {n m : ℕ}

private noncomputable def addressEquiv (m : ℕ) : Fin m × Bool ≃ Fin (2 * m) :=
  Fintype.equivOfCardEq (by simp [Nat.mul_comm])

private noncomputable def tableColumn (x : Fin m → Bool) : Fin m ↪ Fin (2 * m) where
  toFun i := addressEquiv m (i, !(x i))
  inj' _ _ h := congrArg Prod.fst ((addressEquiv m).injective h)

private noncomputable def table (x : Fin m → Bool) :
    Set.powersetCard (Fin (2 * m)) (2 * m / 2) :=
  ⟨univ.map (tableColumn x), by simp⟩

private theorem table_lookup (x : Fin m → Bool) (a : Fin m) (b : Bool) :
    balancedIndex (2 * m) (addressEquiv m (a, b)) (table x) = (b + x a) := by
  have h (i : Fin m) : tableColumn x i = addressEquiv m (i, !(x i)) := rfl
  simp [balancedIndex, table, h, Bool.add_eq_xor]
  cases b <;> cases x a <;> simp

/-- For balanced Index on twice as many addresses, use one complementary pair for
each original address. A PSD factorization restricts to these columns at no cost. -/
theorem balancedIndex_lower_bound {k : ℕ} [NeZero m] {R : Type} [Fintype R] [DecidableEq R]
    {f : (Fin n → Bool) → ℝ} {δ M : ℝ}
    (hk : 0 < k) (hm : 16 * n ≤ m * k) (hf : totalDegree f ≤ 2 * (k - 1))
    (hM : 0 ≤ M) (hb : ∀ z, f z ≤ M)
    (Λ : ((Fin n → Bool) → ℝ) →ₗ[ℝ] ℝ) (hΛ : Λ 1 = 1)
    (hpos : ∀ p, totalDegree p < k → 0 ≤ Λ (p * p))
    (hδ : 0 ≤ δ) (hgap : Λ f ≤ -δ)
    (P : (Fin n → Fin (2 * m)) → Matrix R R ℝ)
    (Q : (Fin n → Set.powersetCard (Fin (2 * m)) (2 * m / 2)) → Matrix R R ℝ)
    (hP : ∀ a, (P a).PosSemidef) (hQ : ∀ x, (Q x).PosSemidef)
    (hfac : ∀ a x, (P a * Q x).trace = f (fun i => balancedIndex (2 * m) (a i) (x i))) :
    2 ^ k * δ ^ 2 ≤ ((Fintype.card R : ℝ) * M) ^ 2 := by
  refine maskedIndex_lower_bound hk hm hf hM hb Λ hΛ hpos hδ hgap
    (fun a b => P (fun i => addressEquiv m (a i, b i)))
    (fun x => Q (fun i => table (x i))) (fun _ _ => hP _) (fun _ => hQ _) ?_
  intro a b x
  rw [hfac]
  unfold maskedIndex
  simp only [table_lookup]

/-- An entrywise approximant of a balanced Index lift is also accurate on the
masked Index submatrix. Both the error and the dimension are preserved. -/
theorem balancedIndex_approx_lower_bound {k : ℕ} [NeZero m] {R : Type}
    [Fintype R] [DecidableEq R] {f : (Fin n → Bool) → ℝ} {δ ξ M : ℝ}
    (hk : 0 < k) (hm : 16 * n ≤ m * k) (hM : 0 ≤ M) (hb : ∀ z, f z ≤ M)
    (hξ : 0 ≤ ξ) (hδ : ξ ≤ δ)
    (hgap : ∀ s, IsSumOfSquares k s → ∃ z, δ ≤ |f z - s z|)
    (P : (Fin n → Fin (2 * m)) → Matrix R R ℝ)
    (Q : (Fin n → Set.powersetCard (Fin (2 * m)) (2 * m / 2)) → Matrix R R ℝ)
    (hP : ∀ a, (P a).PosSemidef) (hQ : ∀ x, (Q x).PosSemidef)
    (hfac : ∀ a x, |f (fun i => balancedIndex (2 * m) (a i) (x i)) - (P a * Q x).trace| ≤ ξ) :
    2 ^ k * (δ - ξ) ^ 2 ≤ ((Fintype.card R : ℝ) * (M + ξ)) ^ 2 := by
  refine maskedIndex_approx_lower_bound hk hm hM hb hξ hδ hgap
    (fun a b => P (fun i => addressEquiv m (a i, b i)))
    (fun x => Q (fun i => table (x i))) (fun _ _ => hP _) (fun _ => hQ _) ?_
  intro a b x
  unfold maskedIndex
  simpa only [table_lookup] using hfac
    (fun i => addressEquiv m (a i, b i)) (fun i => table (x i))

end Cslib.Communication.SoS
