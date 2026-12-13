/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import Lifting.Conical.XORRelaxation
public import Lifting.SoS.Balanced
public import Lifting.SoS.XORGap
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential PSD rank for Max 3-XOR slacks

Rows are instances with a shared threshold valid for the chosen approximation factor.
Columns are Boolean assignments. A single system with a sum-of-squares gap yields
a submatrix by copying its variables and restricting to balanced assignments.

The model here is a PSD factorization of the slacks. The result does not require
any assumption about strict feasibility or dual attainment for an SDP.
-/

public section

namespace Cslib.Communication.SoS

open Finset Cslib.BitString Conical

/-- Every finite family of Max 3-XOR instances with a common right-hand side
and a shared threshold bounding all scaled scores has a PSD factorization
of the slacks, with factors indexed by `R`. The factors may depend on the family. -/
@[expose] def HasXORPSDFactors (N : ℕ) (R : Type) [Fintype R] (r : ℝ) : Prop :=
  ∀ (X : Type) [Fintype X] (M : ℕ), 0 < M →
    ∀ T : X → Fin M → Finset (Fin N), (∀ x i, (T x i).card = 3) →
    ∀ (b : Fin M → Bool) (c : ℝ), c ≤ 1 → (∀ x y, r * score (T x) b y ≤ c) →
      ∃ (P : X → Matrix R R ℝ) (Q : (Fin N → Bool) → Matrix R R ℝ),
        (∀ x, (P x).PosSemidef) ∧ (∀ y, (Q y).PosSemidef) ∧
          ∀ x y, (P x * Q y).trace = c - score (T x) b y

/-- Replicating the variables of a gap instance embeds its lifted slack matrix
into the common factorization. Each variable uses `2 * m` copies. -/
theorem HasXORPSDFactors.lower_bound {N n M m k : ℕ} [NeZero m] {r c δ : ℝ}
    {R : Type} [Fintype R] (h : HasXORPSDFactors N R r) (hN : n * (2 * m) ≤ N)
    (hk : 3 ≤ k) (hm : 16 * n ≤ m * k) (hM : 0 < M)
    (T : Fin M → Finset (Fin n)) (b : Fin M → Bool) (hT : ∀ i, (T i).card = 3)
    (hc : c ≤ 1) (hscore : ∀ z, r * score T b z ≤ c)
    (Λ : ((Fin n → Bool) → ℝ) →ₗ[ℝ] ℝ) (hΛ : Λ 1 = 1)
    (hpos : ∀ p, totalDegree p < k → 0 ≤ Λ (p * p))
    (hδ : 0 ≤ δ) (hgap : c + δ ≤ Λ (score T b)) :
    2 ^ k * δ ^ 2 ≤ (Fintype.card R : ℝ) ^ 2 := by
  classical
  let slot : Fin n × Fin (2 * m) ↪ Fin N :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hN)
  let pick (a : Fin n → Fin (2 * m)) : Fin n ↪ Fin N :=
    ⟨fun i => slot (i, a i), fun _ _ he => congrArg Prod.fst (slot.injective he)⟩
  let pad (x : Fin n → Set.powersetCard (Fin (2 * m)) (2 * m / 2)) :=
    Function.extend slot (fun v => balancedIndex (2 * m) v.2 (x v.1)) (fun _ => false)
  have hpad (a : Fin n → Fin (2 * m)) (x : Fin n → Set.powersetCard (Fin (2 * m)) (2 * m / 2))
      (i : Fin n) : pad x (pick a i) = balancedIndex (2 * m) (a i) (x i) :=
    slot.injective.extend_apply (fun v => balancedIndex (2 * m) v.2 (x v.1))
      (fun _ => false) (i, a i)
  have hrow (a : Fin n → Fin (2 * m)) (y : Fin N → Bool) :
      r * score (fun i => (T i).map (pick a)) b y ≤ c := by
    rw [score_map]
    exact hscore _
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := h (Fin n → Fin (2 * m)) M hM
    (fun a i => (T i).map (pick a)) (fun _ i => (card_map _).trans (hT i)) b c hc hrow
  let f := c • (1 : (Fin n → Bool) → ℝ) - score T b
  have hf : totalDegree f ≤ 2 * (k - 1) := by
    rw [totalDegree_le_iff_mem_lowDegree]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ c (one_mem_lowDegree _))
      (totalDegree_le_iff_mem_lowDegree.mp ((totalDegree_score_le T b hT).trans (by omega)))
  have hb (z) : f z ≤ 1 := by
    have hnn : 0 ≤ score T b z := expect_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
    simp only [f, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact (sub_le_self _ hnn).trans hc
  have hΛf : Λ f ≤ -δ := by
    simp only [f, map_sub, map_smul, hΛ, smul_eq_mul, mul_one]
    linarith
  simpa only [mul_one] using balancedIndex_lower_bound (by omega) hm hf zero_le_one hb Λ hΛ
    hpos hδ hΛf P (fun x => Q (pad x)) hP (fun _ => hQ _) (by
      intro a x
      rw [hPQ, score_map]
      simp only [hpad, f, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one])

private theorem absorb_psd_gap {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℕ, ∀ d s : ℕ, a ≤ d → 2 ^ (4 * d) * δ ^ 2 ≤ (s : ℝ) ^ 2 → 2 ^ d ≤ s := by
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (1 / δ) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨a, ?_⟩
  intro d s hd hs
  have h1 := (div_le_iff₀ hδ).mp (ha.le.trans (pow_le_pow_right₀ (by norm_num) hd))
  have h2 : (2 : ℝ) ^ d ≤ s := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    refine le_trans ?_ hs
    have h3 : (2 : ℝ) ^ d ≤ 2 ^ (2 * d) * δ := calc
      _ ≤ (2 : ℝ) ^ d * (2 ^ d * δ) := le_mul_of_one_le_right (by positivity) h1
      _ = _ := by rw [← mul_assoc, ← pow_add, two_mul]
    exact (pow_le_pow_left₀ (by positivity) h3 2).trans_eq (by
      rw [mul_pow, ← pow_mul, show 2 * d * 2 = 4 * d by omega])
  exact_mod_cast h2

/-- For any fixed factor strictly between one and two, a dimension sufficient
for PSD factorizations of all finite Max 3-XOR slack families must be
exponential in the number of variables, once this number is sufficiently large. -/
theorem max3XOR_psd_lower_bound {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∃ K N₀ : ℕ, 0 < K ∧ ∀ N : ℕ, N₀ ≤ N → ∀ {R : Type} [Fintype R],
      HasXORPSDFactors N R (2 - ε) → 2 ^ (N / K) ≤ Fintype.card R := by
  obtain ⟨B, hB, hg⟩ := xor_sos_gap (show 0 < ε / 8 by positivity)
  obtain ⟨a, ha⟩ := absorb_psd_gap (show 0 < ε / 4 by positivity)
  let m := 16 * B
  let K := B * 4 * (2 * m)
  have hm : 0 < m := Nat.mul_pos (by decide) hB
  let : NeZero m := ⟨hm.ne'⟩
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, (1 + a) * K, hK, ?_⟩
  intro N hN R _ h
  let d := N / K
  have hd : 1 + a ≤ d := (Nat.le_div_iff_mul_le hK).mpr hN
  have hpad : B * (4 * d) * (2 * m) ≤ N := calc
    _ = d * K := by unfold K; ring
    _ ≤ _ := Nat.div_mul_le_self N K
  obtain ⟨M, hM, T, b, hT, hval, Λ, hΛ, hpos, hgap⟩ := hg (4 * d) (by omega)
  have hscore (z) : (2 - ε) * score T b z ≤ 1 - ε / 4 := calc
    _ ≤ (2 - ε) * (1 / 2 + ε / 8) := mul_le_mul_of_nonneg_left (hval z) (by linarith)
    _ ≤ _ := by nlinarith [sq_nonneg ε]
  have hsize : 16 * (B * (4 * d)) ≤ m * (4 * d) := by rw [← Nat.mul_assoc]
  apply ha d _ (by omega)
  exact h.lower_bound hpad (by omega) hsize hM T b hT (by linarith) hscore Λ hΛ hpos
    (by positivity) (by linarith)

end Cslib.Communication.SoS
