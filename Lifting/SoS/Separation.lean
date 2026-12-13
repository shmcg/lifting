/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate slack factorizations from common semidefinite relaxations

For finitely many assignment points, affine slack vectors lie in the closure of
the cone of PSD trace pairings plus nonnegative constants. A strictly separating
functional would supply a signed combination of the points with PSD sum and
negative slack. After normalization this contradicts the objective bound.

This approach needs neither strict feasibility nor a dual attainment hypothesis.
-/

public section

namespace Cslib.Communication.SoS

open Finset Matrix
open scoped BigOperators

variable {R X : Type} [Fintype R] [Fintype X]

-- In finite coordinates we may write the separating functional as a signed weight vector.
private theorem separate_cone (K : Set (X → ℝ)) (hK : Convex ℝ K)
    (hz : 0 ∈ K) (hs : ∀ a : ℝ, 0 ≤ a → ∀ f ∈ K, a • f ∈ K)
    (f : X → ℝ) (hf : f ∉ closure K) :
    ∃ w : X → ℝ, (∑ x, w x * f x) < 0 ∧ ∀ g ∈ K, 0 ≤ ∑ x, w x * g x := by
  classical
  obtain ⟨F, u, hu, hF⟩ := geometric_hahn_banach_point_closed hK.closure isClosed_closure hf
  have hu0 : u < 0 := by simpa using hF 0 (subset_closure hz)
  let w := fun x => F (Pi.single x 1)
  have hrepr (g : X → ℝ) : (∑ x, w x * g x) = F g := by
    have h : (∑ x, g x • (Pi.single x 1 : X → ℝ)) = g := by
      ext x
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [← h, map_sum]
    exact sum_congr rfl fun x _ => by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨w, (hrepr f).trans_lt (hu.trans hu0), ?_⟩
  intro g hg
  rw [hrepr]
  by_contra! hneg
  have hk := hs (u / F g) (div_nonneg_of_nonpos hu0.le hneg.le) g hg
  have he := hF _ (subset_closure hk)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at he
  exact lt_irrefl _ he

-- Test a signed sum on the PSD rank-one matrices to prove that it is itself PSD.
private theorem weighted_psd (Q : X → Matrix R R ℝ) (hQ : ∀ x, (Q x).PosSemidef)
    (w : X → ℝ) (ht : ∀ P : Matrix R R ℝ, P.PosSemidef → 0 ≤ ∑ x, w x * (P * Q x).trace) :
    (∑ x, w x • Q x).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · unfold IsHermitian
    rw [conjTranspose_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [conjTranspose_smul, star_trivial, (hQ x).isHermitian.eq]
  · intro v
    have he : 0 ≤ (vecMulVec v (star v) * ∑ x, w x • Q x).trace := by
      rw [Matrix.mul_sum, trace_sum]
      simp only [Matrix.mul_smul, trace_smul, smul_eq_mul]
      exact ht _ (posSemidef_vecMulVec_self_star v)
    rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at he
    exact he

-- Positive total mass permits normalization to an affine combination.
omit [Fintype R] in
private theorem slack_nonneg (L : AffineSubspace ℝ (Matrix R R ℝ))
    (Q : X → Matrix R R ℝ) (A : Matrix R R ℝ →ₗ[ℝ] ℝ) (d c : ℝ)
    (hL : ∀ x, Q x ∈ L) (hv : ∀ Z ∈ L, Z.PosSemidef → A Z + d ≤ c)
    (w : X → ℝ) (hw : 0 < ∑ x, w x) (hM : (∑ x, w x • Q x).PosSemidef) :
    0 ≤ ∑ x, w x * (c - (A (Q x) + d)) := by
  let s := ∑ x, w x
  have hs : 0 < s := hw
  let M := ∑ x, w x • Q x
  have hmem : s⁻¹ • M ∈ L := by
    have hw' : (∑ x, s⁻¹ * w x) = 1 := by rw [← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
    have hspan : affineSpan ℝ (Set.range Q) ≤ L := affineSpan_le.mpr (Set.range_subset_iff.mpr hL)
    have h := hspan (affineCombination_mem_affineSpan hw' Q)
    rw [affineCombination_eq_linear_combination _ _ _ hw'] at h
    simpa only [M, Finset.smul_sum, smul_smul] using h
  have he := hv _ hmem (hM.smul (inv_pos.mpr hs).le)
  rw [map_smul, smul_eq_mul, ← le_sub_iff_add_le, inv_mul_le_iff₀ hs] at he
  have hrew : (∑ x, w x * (c - (A (Q x) + d))) = s * (c - d) - A M := by
    simp only [M, s, map_sum, map_smul, smul_eq_mul, Finset.sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [hrew]
  exact sub_nonneg.mpr he

/-- Any valid affine objective on an affine slice of the PSD cone admits,
at the specified finite set of feasible points, a uniformly accurate PSD
factorization of its slack with one extra nonnegative scalar. -/
theorem approx_slack [Nonempty X] (L : AffineSubspace ℝ (Matrix R R ℝ))
    (Q : X → Matrix R R ℝ) (A : Matrix R R ℝ →ₗ[ℝ] ℝ) (d c ε : ℝ)
    (hQ : ∀ x, (Q x).PosSemidef) (hL : ∀ x, Q x ∈ L)
    (hv : ∀ Z ∈ L, Z.PosSemidef → A Z + d ≤ c) (he : 0 < ε) :
    ∃ (P : Matrix R R ℝ) (b : ℝ), P.PosSemidef ∧ 0 ≤ b ∧
      ∀ x, |(P * Q x).trace + b - (c - (A (Q x) + d))| ≤ ε := by
  classical
  let K : Set (X → ℝ) := {g | ∃ (P : Matrix R R ℝ) (b : ℝ), P.PosSemidef ∧ 0 ≤ b ∧
    g = fun x => (P * Q x).trace + b}
  have hz : 0 ∈ K := ⟨0, 0, PosSemidef.zero, le_rfl, by ext; simp⟩
  have hs (a : ℝ) (ha : 0 ≤ a) : ∀ g ∈ K, a • g ∈ K := by
    rintro _ ⟨P, b, hp, hb, rfl⟩
    refine ⟨a • P, a * b, hp.smul ha, mul_nonneg ha hb, ?_⟩
    ext x
    simp only [Pi.smul_apply, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_add]
  have hadd : ∀ g ∈ K, ∀ g' ∈ K, g + g' ∈ K := by
    rintro _ ⟨P, b, hp, hb, rfl⟩ _ ⟨P', b', hp', hb', rfl⟩
    refine ⟨P + P', b + b', hp.add hp', add_nonneg hb hb', ?_⟩
    ext x
    simp only [Pi.add_apply, add_mul, trace_add]
    ring
  have hconv : Convex ℝ K :=
    fun _ hg _ hg' _ _ ha hb _ => hadd _ (hs _ ha _ hg) _ (hs _ hb _ hg')
  let f := fun x => c - (A (Q x) + d)
  have hcl : f ∈ closure K := by
    by_contra hf
    obtain ⟨w, hw, hwK⟩ := separate_cone K hconv hz hs f hf
    have hsum : 0 ≤ ∑ x, w x := by
      have h := hwK 1 ⟨0, 1, PosSemidef.zero, zero_le_one, by ext; simp⟩
      simpa using h
    have hM := weighted_psd Q hQ w (fun P hp => hwK _ ⟨P, 0, hp, le_rfl, by simp⟩)
    -- Adding one assignment to a large multiple of the separator handles
    -- a zero total mass without any interiority assumption.
    let x₀ : X := Classical.arbitrary X
    obtain ⟨n, hn⟩ := exists_nat_gt (f x₀ / -(∑ x, w x * f x))
    have hneg := (div_lt_iff₀ (neg_pos.mpr hw)).mp hn
    let v := fun x => (n : ℝ) * w x + if x = x₀ then 1 else 0
    have hvsum : 0 < ∑ x, v x := by
      simp only [v, sum_add_distrib, ← Finset.mul_sum, Fintype.sum_ite_eq']
      positivity
    have hvM : (∑ x, v x • Q x).PosSemidef := by
      have hcomb : (∑ x, v x • Q x) = (n : ℝ) • (∑ x, w x • Q x) + Q x₀ := by
        simp only [v, add_smul, ite_smul, zero_smul, one_smul, sum_add_distrib,
          Fintype.sum_ite_eq', Finset.smul_sum, smul_smul]
      rw [hcomb]
      exact (hM.smul (Nat.cast_nonneg n)).add (hQ x₀)
    have hnon : 0 ≤ ∑ x, v x * f x := slack_nonneg L Q A d c hL hv v hvsum hvM
    simp only [v, add_mul, ite_mul, zero_mul, one_mul, sum_add_distrib, Fintype.sum_ite_eq',
      mul_assoc, ← Finset.mul_sum] at hnon
    linarith
  obtain ⟨g, ⟨P, b, hp, hb, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hcl ε he
  refine ⟨P, b, hp, hb, fun x => ?_⟩
  rw [← Real.dist_eq, dist_comm]
  exact (dist_le_pi_dist f _ x).trans hdist.le

end Cslib.Communication.SoS
