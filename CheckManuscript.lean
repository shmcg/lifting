import Lifting.Index.SpacedRealDegree
import Lifting.Index.TripleBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical checks for the December 15 manuscript

Run `lake env lean CheckManuscript.lean` after building the library. The
simulation and partition results below use the stronger library theorems.
The separate inequalities check intermediate steps in the paper proof.
-/

namespace Manuscript
open Cslib.Communication Cslib.Communication.Lifting Cslib.Logic.PL.StabbingPlanes

variable {ι Z : Type*}

/-- Theorem 1.1, including a possible depth of zero. -/
theorem simulation [Finite ι] (r : (ι → Bool) → Z → Prop)
    (p : RealProtocol (ι → Fin 16) (ι → BalancedTable (Fin 16)) Z)
    (hp : ∀ x y, r (fun i => decide (x i ∈ (y i).val)) (p.run x y)) :
    ∃ q : Protocol (ι → Fin 8) (ι → BalancedTable (Fin 8)) Z,
      q.depth ≤ 5000 * p.depth ∧
      ∀ x y, r (fun i => decide (x i ∈ (y i).val)) (q.run x y) := by
  obtain ⟨q, hq, h⟩ := exists_balanced16_protocol r p hp
  exact ⟨q, by omega, h⟩

/-- Theorem 1.2. The sets and path are chosen before the logical completion. -/
theorem rectangle [Finite ι] (p : RealProtocol (ι → Fin 16) (ι → BalancedTable (Fin 16)) Z) :
    ∃ I : Finset ι, I.card ≤ 2 ^ (4544 * p.depth) ∧
      ∃ q : Protocol (I → Fin 8) (I → BalancedTable (Fin 8)) Z,
        q.depth ≤ 5000 * p.depth ∧
        ∀ x y, ∃ (A : Set (ι → Fin 16)) (B : Set (ι → BalancedTable (Fin 16))) (path : List Bool),
          (∀ a ∈ A, ∀ b ∈ B, p.run a b = q.run x y ∧ comparisonPath p a b = path) ∧
          ∀ z : ι → Bool, (∀ i : I, z i = decide (x i ∈ (y i).val)) →
            ∃ a ∈ A, ∃ b ∈ B, ∀ i, decide (a i ∈ (b i).val) = z i := by
  obtain ⟨I, hI, q, hd, hr⟩ := exists_balanced16_rectangle p
  exact ⟨I, hI.trans (Nat.pow_le_pow_right (by decide) (by omega)), q, by omega, hr⟩

/-- Theorem 5.1, giving a partition with the advertised bound over every field. -/
theorem partition [Fintype ι] [Fintype Z] (F : Type*) [Field F]
    (r : (ι → Bool) → Z → Prop)
    (p : RealProtocol (ι → Fin 16) (ι → BalancedTable (Fin 16)) Z)
    (hp : ∀ x y, r (fun i => decide (x i ∈ (y i).val)) (p.run x y)) :
    ∃ e : Z → Finset ι → F, (∀ i S, 40000 * p.depth < S.card → e i S = 0) ∧
      (∀ z i, ¬ r z i → evalMultilinear (e i) z = 0) ∧
      ∀ z, (∑ i, evalMultilinear (e i) z) = 1 := by
  obtain ⟨e, hd, hv, hs⟩ := Spaced.exists_partition_of_real_protocol F r p hp
  exact ⟨e, fun i S h => hd i S (by omega), hv, hs⟩

/-- The scalar estimate in the pair lemma. Write t = x^4 to avoid derivatives. -/
theorem pair_minorant (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 16) :
    1 + 7/4 * (t-1) + 7/16 * (t-1)^2 ≤ t ^ (7/4 : ℝ) := by
  let x := t ^ ((4 : ℝ)⁻¹)
  have hx : 0 ≤ x := Real.rpow_nonneg ht _
  have h4 : x ^ 4 = t := by
    simpa using Real.rpow_inv_natCast_pow ht (by decide : (4 : ℕ) ≠ 0)
  have hx' : x ≤ 2 := by
    apply (pow_le_pow_iff_left₀ hx (by norm_num) (by decide : (4 : ℕ) ≠ 0)).mp
    rw [h4]
    norm_num
    exact ht'
  have h7 : t ^ (7/4 : ℝ) = x ^ 7 := by
    rw [div_eq_mul_inv, mul_comm, show (7 : ℝ) = (↑(7 : ℕ) : ℝ) by norm_num,
        Real.rpow_mul_natCast ht]
  have hpos : 0 ≤ 2-x := sub_nonneg.mpr hx'
  have hcert : 0 ≤ (x-1)^2 *
      ((2-x)*(7*x^5 + 12*x^4 + 13*x^3 + 6*x^2) + 3*x^2 + 10*x + 5) := by
    positivity
  rw [h7, ← h4]
  linarith only [hcert]

/-- The two quantitative choices in the inclusion-graph argument. -/
theorem expansion_constants :
    (1 - 1 / (2 : ℝ)^20)^4 * (1 + 1 / (2 : ℝ)^17) ≥ 1 ∧
      (32 / (7 * (1 / (2 : ℝ)^20)^2))^2 ≤ 2^85 := by
  norm_num

/-- The cutoff probability with the paper's 224 halvings per comparison. -/
theorem cutoff {c : ℕ} (hc : 1 ≤ c) {r : ℝ} (hr : r ≤ (2 : ℝ)^(234*c)) :
    4 * r * ((2 : ℝ) ^ (224 * c))⁻¹ ^ (8 / 7 : ℝ) ≤
      ((127 / 128 : ℝ) ^ (224 * c) * (1 / 128 : ℝ) ^ c) ^ 2 := by
  have hb : r ≤ (2 : ℝ)^(224*c) * 1024^c := by
    rw [show (1024 : ℝ) = 2^10 by norm_num, ← pow_mul, ← pow_add,
      show 224*c + 10*c = 234*c by omega]
    exact hr
  refine long_history_budget (k := 256) hc hb (by norm_num) (by norm_num) (by norm_num) ?_
  rw [show (224 : ℕ) = 14 * 16 by decide, show (256 : ℕ) = 16 * 16 by decide,
    pow_mul, pow_mul, pow_mul]
  norm_num

/-- The influence exponent times seven, and the two message costs. -/
theorem seed_ledger (c : ℕ) (hc : 1 ≤ c) :
    7 * (85 + 448*c + 41*c + 2) < 4096*c ∧
      448*c + 4096*c = 4544*c ∧ 4544*c + 2 + 2*(224*c) ≤ 5000*c := by
  omega

#print axioms simulation
#print axioms rectangle
#print axioms partition
#print axioms pair_minorant
#print axioms expansion_constants
#print axioms cutoff
#print axioms seed_ledger
end Manuscript
