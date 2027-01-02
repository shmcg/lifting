module

public import Lifting.Balanced.Signed
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# The spectral threshold is ordinary rank two

If the signs do not factor, for each column y there is a 2 by 2 minor
through y on which the products of signs on the two rows disagree. The
two associated Cauchy--Schwarz defects control the square of any function
at y, hence also its mean square. This gives a quantitative spectral gap.
-/

noncomputable section
namespace Balanced
open Finset
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y]

def Factorable (G : Gadget X Y) : Prop :=
  ∃ a : X → ℝ, ∃ b : Y → ℝ, (∀ x, a x = 1 ∨ a x = -1) ∧
    (∀ y, b y = 1 ∨ b y = -1) ∧ ∀ x y, G.g x y = a x * b y

theorem factorable_flip (G : Gadget X Y) : Factorable G.flip ↔ Factorable G := by
  constructor
  · rintro ⟨b,a,hb,ha,h⟩
    exact ⟨a,b,ha,hb,fun x y => (h y x).trans (mul_comm _ _)⟩
  · rintro ⟨a,b,ha,hb,h⟩
    exact ⟨b,a,hb,ha,fun y x => (h x y).trans (mul_comm _ _)⟩

namespace Signed

lemma sign_sq {u : ℝ} (h : u = 1 ∨ u = -1) : u ^ 2 = 1 := by
  rcases h with rfl | rfl <;> norm_num

lemma sign_mul {u v : ℝ} (h : u = 1 ∨ u = -1) (k : v = 1 ∨ v = -1) :
    u * v = 1 ∨ u * v = -1 := by
  rcases h with rfl | rfl <;> rcases k with rfl | rfl <;> norm_num

private theorem base_factor (G : Gadget X Y) (i : X) (j : Y)
    (h : ∀ x y, G.g x y * G.g i j = G.g x j * G.g i y) : Factorable G := by
  refine ⟨fun x => G.g x j, fun y => G.g i y * G.g i j, fun x => G.sign x j,
    fun y => sign_mul (G.sign i y) (G.sign i j), fun x y => ?_⟩
  rw [← mul_assoc, ← h, mul_assoc, ← sq, sign_sq (G.sign i j), mul_one]

private theorem rank_le_one [Nonempty X] [Nonempty Y] (G : Gadget X Y)
    (hr : (Matrix.of G.g).rank ≤ 1) : Factorable G := by
  classical
  let M := Matrix.of G.g
  let i := Classical.arbitrary X
  let j := Classical.arbitrary Y
  have hm : ∃ (u : Fin M.rank → X → ℝ) (v : Fin M.rank → Y → ℝ),
      ∀ x y, G.g x y = ∑ k, u k x * v k y := by
    rw [← M.finrank_span_range_col]
    let V := Submodule.span ℝ (Set.range M.col)
    let B := Module.finBasis ℝ V
    let c (y : Y) : V := ⟨M.col y, Submodule.subset_span (Set.mem_range_self y)⟩
    refine ⟨fun k => (B k).val, fun k y => B.repr (c y) k, ?_⟩
    intro x y
    have h := congrArg (fun z : V => (z.val : X → ℝ) x) (B.sum_repr (c y))
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h
    rw [Finset.sum_apply] at h
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using! h.symm
  refine base_factor G i j ?_
  have hm' : M.rank = 0 ∨ M.rank = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp hr
  rcases hm' with hr'|hr' <;> rw [hr'] at hm <;> obtain ⟨u,v,huv⟩ := hm <;>
    intro x y <;> simp [huv]; ring

private theorem opposite [Nonempty X] (G : Gadget X Y)
    (hg : ¬ Factorable G) (y : Y) :
    ∃ x x' : X, ∃ z : Y, G.g x y * G.g x z = -(G.g x' y * G.g x' z) := by
  classical
  let i := Classical.arbitrary X
  by_contra! h
  apply hg
  apply base_factor G i y
  intro x z
  have hx := h x i z
  rcases G.sign x y with h₁|h₁ <;> rcases G.sign x z with h₂|h₂ <;>
    rcases G.sign i y with h₃|h₃ <;> rcases G.sign i z with h₄|h₄ <;>
    simp [h₁,h₂,h₃,h₄] at hx ⊢

end Signed

theorem not_factorable_iff_rank [Nonempty X] [Nonempty Y] (G : Gadget X Y) :
    ¬ Factorable G ↔ 2 ≤ (Matrix.of G.g).rank := by
  constructor
  · intro hn
    exact Nat.lt_of_not_ge (fun hr => hn (Signed.rank_le_one G hr))
  · rintro hr ⟨a,b,_,_,h⟩
    have hm : Matrix.of G.g = Matrix.vecMulVec a b := by ext x y; exact h x y
    rw [hm] at hr
    exact (show ¬ 2 ≤ 1 by decide) (hr.trans (Matrix.rank_vecMulVec_le a b))


namespace Signed

private lemma four_squares {a b c d t : ℝ} (h : a - b + (c - d) = 2*t) :
    t^2 ≤ a^2 + b^2 + c^2 + d^2 := by
  nlinarith [sq_nonneg (a+b), sq_nonneg (c+d), sq_nonneg (a-b-(c-d)),
    congrArg (fun z : ℝ => z^2) h]

private lemma defect_bound [Nonempty X] [Nonempty Y] (G : Gadget X Y)
    (hg : ¬ Factorable G) (f : Y → ℝ) :
    (𝔼 y, f y ^ 2) ≤ 4 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) *
      ((𝔼 y, f y ^ 2) - 𝔼 x, (𝔼 y, G.g x y * f y)^2) := by
  let a := fun x => 𝔼 y, G.g x y * f y
  let d := fun x y => G.g x y * f y - a x
  let D := ∑ x, ∑ y, d x y ^ 2
  have ed : (𝔼 x, 𝔼 y, d x y ^ 2) = (𝔼 y, f y ^ 2) - 𝔼 x, (a x)^2 := by
    have hs (x : X) : (𝔼 y, d x y ^ 2) = (𝔼 y, f y ^ 2) - (a x)^2 := by
      simp only [d, sub_sq, mul_pow, fun (y : Y) => sign_sq (G.sign x y), one_mul,
        expect_sub_distrib, expect_add_distrib, Fintype.expect_const, ← expect_mul, ← mul_expect]
      unfold a
      ring
    simp_rw [hs]
    rw [expect_sub_distrib, Fintype.expect_const]
  have hD : D = (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) *
      ((𝔼 y, f y ^ 2) - 𝔼 x, (a x)^2) := by
    rw [← ed, Fintype.expect_eq_sum_div_card]
    simp_rw [Fintype.expect_eq_sum_div_card]
    unfold D
    have hx : (Fintype.card X : ℝ) ≠ 0 := by positivity
    have hy : (Fintype.card Y : ℝ) ≠ 0 := by positivity
    simp only [div_eq_mul_inv, ← sum_mul]
    field_simp
  have hd (x : X) (z y : Y) : (G.g x y * d x z)^2 ≤ D := by
    rw [mul_pow, sign_sq (G.sign x y), one_mul]
    exact (single_le_sum (f := fun t => d x t ^ 2) (fun _ _ => sq_nonneg _) (mem_univ z)).trans
      (single_le_sum (f := fun s => ∑ t, d s t ^ 2)
        (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ x))
  have h (y : Y) : f y ^ 2 ≤ 4 * D := by
    obtain ⟨x, x', z, hz⟩ := opposite G hg y
    have ht (i : X) : G.g i y * d i y - G.g i y * d i z =
        f y - (G.g i y * G.g i z) * f z := by
      unfold d
      rw [← mul_sub, sub_sub_sub_cancel_right, mul_sub, ← mul_assoc, ← sq, sign_sq (G.sign i y)]
      ring
    have hh : G.g x y * d x y - G.g x y * d x z +
        (G.g x' y * d x' y - G.g x' y * d x' z) = 2 * f y := by
      rw [ht, ht, hz]
      ring
    exact (four_squares hh).trans (by linarith only [hd x y y, hd x z y, hd x' y y, hd x' z y])
  refine (expect_le_expect (s := univ) (fun y _ => h y)).trans_eq ?_
  rw [Fintype.expect_const, hD]
  unfold a
  ring

theorem spectral_of_not_factorable [Nonempty X] [Nonempty Y] (G : Gadget X Y)
    (hg : ¬ Factorable G) :
    Spectral G (√(1 + (4 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ))⁻¹)) := by
  intro v
  let C := 4 * (Fintype.card X : ℝ) * (Fintype.card Y : ℝ)
  let a := fun x => 𝔼 y, G.g x y * v y
  let μ := 𝔼 y, v y
  have hc : 0 < C := by unfold C; positivity
  have he : (𝔼 y, (v y - μ)^2) = (𝔼 y, v y ^ 2) - μ^2 := by
    simp only [sub_sq, expect_sub_distrib, expect_add_distrib, Fintype.expect_const,
      ← expect_mul, ← mul_expect]
    unfold μ
    ring
  have hv (x : X) : (𝔼 y, G.g x y * (v y - μ)) = a x := by
    simp only [mul_sub, expect_sub_distrib, ← expect_mul, G.row, zero_mul, sub_zero, a]
  have hd := defect_bound G hg (fun y => v y - μ)
  simp_rw [he, hv] at hd
  change _ ≤ C * _ at hd
  have hnn : 0 ≤ (𝔼 y, v y ^ 2) - μ^2 := by
    rw [← he]
    exact expect_nonneg (fun _ _ => sq_nonneg _)
  have hnn' := nonneg_of_mul_nonneg_right (hnn.trans hd) hc
  change μ^2 + (𝔼 x, (√(1+C⁻¹) * a x)^2) ≤ _
  simp only [mul_pow, Real.sq_sqrt (show 0 ≤ 1 + C⁻¹ by positivity), ← mul_expect]
  apply le_of_mul_le_mul_left _ hc
  linear_combination hd + hnn' + (𝔼 x, a x ^ 2) * (mul_inv_cancel₀ hc.ne')

end Signed

theorem exists_spectral_iff [Nonempty X] [Nonempty Y] (G : Gadget X Y) :
    (∃ l : ℝ, 1 < l ∧ Spectral G l) ↔ ¬ Factorable G := by
  constructor
  · rintro ⟨l,hl,hs⟩ ⟨a,b,ha,hb,hab⟩
    have he (x : X) : (𝔼 y, G.g x y * b y) = a x := by
      simp only [hab, mul_assoc, ← sq, fun y => Signed.sign_sq (hb y), mul_one,
        Fintype.expect_const]
    have h := hs b
    simp only [he, mul_pow, fun x => Signed.sign_sq (ha x), fun y => Signed.sign_sq (hb y),
      mul_one, Fintype.expect_const] at h
    nlinarith [sq_nonneg (𝔼 y, b y)]
  · intro hg
    refine ⟨_, ?_, Signed.spectral_of_not_factorable G hg⟩
    rw [Real.lt_sqrt (by norm_num)]
    simp
    positivity

end Balanced

