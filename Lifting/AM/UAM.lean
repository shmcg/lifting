/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Bound
public import Lifting.AM.UAM.Positive
public import Lifting.AM.UAM.Rectangles

/-!
# Unambiguous AM communication for disjointness

For a distribution on covers with at most 2^c labels, the assumption of
at most one accepting label applies on every disjoint input for every
tape. Soundness is required only for inputs with exactly one intersection.

The public theorem is `UAM.lower_bound`. Its hypotheses are in
`UAM.Protocol` and `UAM.Cover`.
-/

@[expose] public section

noncomputable section
namespace UAM

variable {n c : ℕ} {Ω : Type} [Fintype Ω]

/-- The fourth-power inequality for arbitrary real tape weights. -/
theorem lower_bound (P : Protocol n c Ω) : n ≤ 10^21 * (c+1)^4 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun r _ =>
    mul_le_mul_of_nonneg_left (cover_bound (P.cover r)) (P.nonneg r)
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, P.total, one_mul] at h
  apply final_bound
  linarith only [totalMass_yes P, totalMass_no P, h]

/-- An equivalent communication lower bound up to absolute constants. -/
theorem fourth_root (P : Protocol n c Ω) :
    (n : ℝ) ^ (1/4 : ℝ) ≤ 10^6 * ((c:ℝ)+1) :=
  fourth_root_bound n c (lower_bound P)

/-- The communication lower bound with no additive loss for n ≥ 4. -/
theorem uam_disjointness (P : Protocol n c Ω) (hn : 4 ≤ n) :
    (n : ℝ) ^ (1/4 : ℝ) / 2000000 ≤ (c : ℝ) := by
  have hc : (1:ℝ) ≤ c := by exact_mod_cast positive P hn
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2000000)).mpr
  linarith only [fourth_root P, hc]

open scoped Classical in
/-- Direct formulation using the rectangle families themselves. The family
and its finite label type can depend on the public tape. -/
theorem rectangle_lower_bound
    (ι : Ω → Type) [∀ r, Fintype (ι r)]
    (A B : ∀ r, ι r → Set (W n)) (μ : Ω → ℝ)
    (size : ∀ r, Fintype.card (ι r) ≤ 2^c)
    (nonneg : ∀ r, 0 ≤ μ r) (total : ∑ r, μ r = 1)
    (unique : ∀ r x y, apart x y → ∀ i j,
      x ∈ A r i → y ∈ B r i → x ∈ A r j → y ∈ B r j → i = j)
    (yes : ∀ x y, apart x y →
      (2:ℝ)/3 ≤ ∑ r, if ∃ i, x ∈ A r i ∧ y ∈ B r i then μ r else 0)
    (no : ∀ x y, oneCommon x y →
      (∑ r, if ∃ i, x ∈ A r i ∧ y ∈ B r i then μ r else 0) ≤ (1:ℝ)/3)
    (hn : 4 ≤ n) :
    (n : ℝ) ^ (1/4 : ℝ) / 2000000 ≤ (c : ℝ) := by
  let P : Protocol n c Ω := {
    cover := fun r => pad (A r) (B r) (size r) (unique r)
    weight := μ
    nonneg := nonneg
    total := total
    yes := by
      intro x y h
      simp only [pad_hit]
      exact yes x y h
    no := by
      intro x y h
      simp only [pad_hit]
      exact no x y h
  }
  exact uam_disjointness P hn

end UAM
