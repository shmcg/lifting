module

public import Lifting.Collision.Word
public import Lifting.Collision.Matching
public import Lifting.Collision.Rect
public import Lifting.Conical.Certificate
public import Lifting.Conical.Local
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Transporting the matching law to rectangles

Logical words are indexed by pigeon, then bit. We flatten the two coordinates
for the conical expansion and unflatten each resulting subcube. The same
functional controls all rectangles, including those formed by further
refining transcripts.
-/


@[expose] public section

namespace Collision

noncomputable section

open Finset Cslib.Communication.Conical
open scoped BigOperators

variable {n ℓ : ℕ}

private def unflatten (n ℓ : ℕ) {α : Type} : (Fin (n * ℓ) → α) ≃ (Fin n → Fin ℓ → α) where
  toFun a i j := a (finProdFinEquiv (i, j))
  invFun a b := a (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2
  left_inv a := by funext b; exact congrArg a (finProdFinEquiv.apply_symm_apply b)
  right_inv a := by funext i j; simp

private theorem unflatten_width (τ : Fin (n * ℓ) → Option Bool) :
    mwidth (unflatten n ℓ τ) = width τ := by
  rw [mwidth, width, card_filter, card_filter]
  exact Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)

private theorem unflatten_cube (τ : Fin (n * ℓ) → Option Bool)
    (w : Fin n → Fin ℓ → Bool) :
    mcube (unflatten n ℓ τ) w = subcube τ ((unflatten n ℓ).symm w) := by
  have hfw (i : Fin n) (j : Fin ℓ) : (unflatten n ℓ).symm w (finProdFinEquiv (i,j)) = w i j :=
    congrFun (congrFun ((unflatten n ℓ).apply_symm_apply w) i) j
  have he : (∀ i j, unflatten n ℓ τ i j = none ∨ unflatten n ℓ τ i j = some (w i j)) ↔
      ∀ b, τ b = none ∨ τ b = some ((unflatten n ℓ).symm w b) := by
    constructor
    · intro h b
      obtain ⟨⟨i,j⟩, rfl⟩ := finProdFinEquiv.surjective b
      rw [hfw]
      exact h i j
    · intro h i j
      have hh := h (finProdFinEquiv (i,j))
      rw [hfw] at hh
      exact hh
  simp only [mcube, subcube, he]

private abbrev Flat (n ℓ : ℕ) := Fin (n * ℓ) → Symbol

/-- Fiber average turned into a linear map on raw matrices. -/
private def prof (n ℓ : ℕ) :
    (Raw n ℓ → Raw n ℓ → ℝ) →ₗ[ℝ] ((Fin n → Fin ℓ → Bool) → ℝ) where
  toFun M w := 𝔼 x : Flat n ℓ, 𝔼 y : Flat n ℓ,
    (∏ b, if maskedIP (x b) (y b) = (unflatten n ℓ).symm w b then (2 : ℝ) else 0) *
      M (unflatten n ℓ x) (unflatten n ℓ y)
  map_add' M N := by
    funext w
    simp only [Pi.add_apply, mul_add, expect_add_distrib]
  map_smul' c M := by
    funext w
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_expect]
    refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
    exact mul_left_comm _ _ _

private theorem prof_outer (u v : Raw n ℓ → ℝ) (w : Fin n → Fin ℓ → Bool) :
    prof n ℓ (fun x y => u x * v y) w =
      profile maskedIP (u ∘ unflatten n ℓ) (v ∘ unflatten n ℓ) ((unflatten n ℓ).symm w) := by
  simp only [prof, LinearMap.coe_mk, AddHom.coe_mk, profile, Function.comp_apply, mul_assoc]

private theorem prof_one :
    prof n ℓ (fun _ _ => 1) = fun _ => 1 := by
  funext w
  have h := prof_outer (n := n) (ℓ := ℓ) (fun _ => 1) (fun _ => 1) w
  simp only [one_mul, Function.comp_def] at h
  exact h.trans (profile_one mixing_maskedIP.mass _)

private theorem prof_support {M : Raw n ℓ → Raw n ℓ → ℝ}
    {w : Fin n → Fin ℓ → Bool} (h : ∀ x y, z x y = w → M x y = 0) :
    prof n ℓ M w = 0 := by
  refine expect_eq_zero fun x _ => expect_eq_zero fun y _ => ?_
  rw [prod_ite_zero]
  split
  · next hw =>
    rw [h _ _ _, mul_zero]
    have he : (fun b => maskedIP (x b) (y b)) = (unflatten n ℓ).symm w :=
      funext fun b => hw b (mem_univ _)
    exact (congrArg (unflatten n ℓ) he).trans ((unflatten n ℓ).apply_symm_apply w)
  · exact zero_mul _

private theorem prof_expansion (u v : Raw n ℓ → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    ∃ c : (Fin (n * ℓ) → Option Bool) → ℝ, (∀ τ, 0 ≤ c τ) ∧
      prof n ℓ (fun x y => u x * v y) = ∑ τ, c τ • mcube (unflatten n ℓ τ) ∧
      (∑ τ, (2 : ℝ) ^ width τ * c τ) ≤ Real.sqrt (𝔼 x, u x ^ 2) *
        Real.sqrt (𝔼 y, v y ^ 2) := by
  obtain ⟨c, hc, he, hb⟩ := mixing_maskedIP.expansion (le_refl 10)
    (u := u ∘ unflatten n ℓ) (v := v ∘ unflatten n ℓ)
    (fun _ => hu _) (fun _ => hv _)
  refine ⟨c, hc, ?_, ?_⟩
  · funext w
    simp only [prof_outer, he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unflatten_cube]
  · have heq (f : Raw n ℓ → ℝ) :
        (𝔼 x, (f ∘ unflatten n ℓ) x ^ 2) = 𝔼 x, f x ^ 2 :=
      Fintype.expect_equiv (unflatten n ℓ) _ _ (fun _ => rfl)
    rw [heq, heq, show (10 : ℝ) / 5 = 2 by norm_num] at hb
    exact hb


private theorem rect_expansion (A B : Finset (Raw n ℓ)) :
    ∃ c : (Fin (n * ℓ) → Option Bool) → ℝ, (∀ τ, 0 ≤ c τ) ∧
      prof n ℓ (rect A B) = ∑ τ, c τ • mcube (unflatten n ℓ τ) ∧
      (∑ τ, (2 : ℝ) ^ width τ * c τ) ≤
        Real.sqrt ((A.card : ℝ) / Fintype.card (Raw n ℓ)) := by
  let flag (S : Finset (Raw n ℓ)) (x : Raw n ℓ) := if x ∈ S then (1 : ℝ) else 0
  have hflag (S : Finset (Raw n ℓ)) (x : Raw n ℓ) : 0 ≤ flag S x := by
    unfold flag
    split <;> simp
  obtain ⟨c, hc, hprof, hb⟩ := prof_expansion (flag A) (flag B) (hflag A) (hflag B)
  have he : rect A B = fun x y => flag A x * flag B y := by
    funext x y
    unfold rect flag
    split_ifs <;> simp_all
  rw [he]
  refine ⟨c, hc, hprof, hb.trans ?_⟩
  have hp : (𝔼 x, flag A x ^ 2) = (A.card : ℝ) / Fintype.card (Raw n ℓ) := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [flag]
  rw [hp]
  apply mul_le_of_le_one_right (Real.sqrt_nonneg _)
  apply Real.sqrt_le_one.mpr
  refine expect_le univ_nonempty fun x _ => ?_
  unfold flag
  split <;> simp

private theorem cube_support {A B : Finset (Raw n ℓ)}
    {c : (Fin (n * ℓ) → Option Bool) → ℝ} (hc : ∀ τ, 0 ≤ c τ)
    (he : prof n ℓ (rect A B) = ∑ τ, c τ • mcube (unflatten n ℓ τ))
    {i j : Fin n} (h : ∀ x ∈ A, ∀ y ∈ B, z x y i = z x y j)
    {τ : Fin (n * ℓ) → Option Bool} (hτ : c τ ≠ 0)
    (w : Fin n → Fin ℓ → Bool) (hw : mcube (unflatten n ℓ τ) w ≠ 0) :
    w i = w j := by
  by_contra hn
  have hz : prof n ℓ (rect A B) w = 0 := by
    apply prof_support
    intro x y hxy
    unfold rect
    exact ite_eq_right fun hmem => hn (hxy ▸ h x hmem.1 y hmem.2)
  rw [he, Finset.sum_apply] at hz
  simp only [Pi.smul_apply, smul_eq_mul] at hz
  have hle : c τ * mcube (unflatten n ℓ τ) w ≤ 0 := by
    rw [← hz]
    refine single_le_sum (f := fun σ => c σ * mcube (unflatten n ℓ σ) w)
      (fun σ _ => mul_nonneg (hc σ) ?_) (mem_univ τ)
    unfold mcube
    split <;> simp
  have hpos : 0 < mcube (unflatten n ℓ τ) w := by
    refine lt_of_le_of_ne ?_ (Ne.symm hw)
    unfold mcube
    split <;> simp
  exact (mul_pos (lt_of_le_of_ne (hc τ) (Ne.symm hτ)) hpos).not_ge hle


/-- Wide terms together cost at most the reciprocal exponential tail. -/
private theorem small_of_narrow_nonpos {α : Type} [Fintype α] {d : ℕ}
    {c : α → ℝ} {w : α → ℕ} (hc : ∀ i, 0 ≤ c i)
    (hb : (∑ i, (2 : ℝ) ^ w i * c i) ≤ 1) (f : α → ℝ)
    (hone : ∀ i, f i ≤ 1) (hnp : ∀ i, c i ≠ 0 → w i ≤ d → f i ≤ 0) :
    (∑ i, c i * f i) ≤ 1 / (2 : ℝ) ^ d := by
  rw [le_div_iff₀ (pow_pos zero_lt_two d), sum_mul]
  refine (sum_le_sum fun i _ => ?_).trans hb
  by_cases hci : c i = 0
  · simp [hci]
  rw [mul_assoc, mul_comm _ (c i)]
  apply mul_le_mul_of_nonneg_left _ (hc i)
  by_cases hwi : w i ≤ d
  · exact (mul_nonpos_of_nonpos_of_nonneg (hnp i hci hwi)
      (pow_nonneg zero_le_two _)).trans (pow_nonneg zero_le_two _)
  · exact (mul_le_of_le_one_left (pow_nonneg zero_le_two _) (hone i)).trans
      (pow_le_pow_right₀ one_le_two (le_of_not_ge hwi))

/-- The conically lifted matching functional. Row-small rectangles have small
absolute weight. Every rectangle has exponentially small negative part, and a
rectangle forcing a specified collision also has exponentially small positive part. -/
theorem functional {n ℓ : ℕ} (hl : 0 < ℓ) :
    ∃ L : (Raw n ℓ → Raw n ℓ → ℝ) →ₗ[ℝ] ℝ, L (fun _ _ => 1) = 1 ∧
      ∀ A B : Finset (Raw n ℓ),
        |L (rect A B)| ≤ Real.sqrt ((A.card : ℝ) / Fintype.card (Raw n ℓ)) ∧
        -(1 / (2 : ℝ) ^ (2 ^ ℓ : ℕ)) ≤ L (rect A B) ∧
        (∀ i j, i ≠ j → (∀ x ∈ A, ∀ y ∈ B, z x y i = z x y j) →
          |L (rect A B)| ≤ 1 / (2 : ℝ) ^ (2 ^ ℓ : ℕ)) := by
  refine ⟨(matching n ℓ).comp (prof n ℓ), ?_, ?_⟩
  · rw [LinearMap.comp_apply, prof_one, matching_one]
  intro A B
  obtain ⟨c, hc, he, hb⟩ := rect_expansion A B
  have hsize : Real.sqrt ((A.card : ℝ) / Fintype.card (Raw n ℓ)) ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    apply (div_le_one (by exact_mod_cast Fintype.card_pos)).mpr
    exact_mod_cast card_le_univ A
  let f (τ : Fin (n * ℓ) → Option Bool) := matching n ℓ (mcube (unflatten n ℓ τ))
  have hab (τ) : |f τ| ≤ 1 := matching_abs _
  have hneg : -(1 / (2 : ℝ) ^ (2 ^ ℓ : ℕ)) ≤ ∑ τ, c τ * f τ := by
    rw [neg_le, ← sum_neg_distrib]
    simp only [← mul_neg]
    refine small_of_narrow_nonpos hc (hb.trans hsize) (fun τ => -f τ)
      (fun τ => (neg_le_abs _).trans (hab τ)) ?_
    intro τ _ hw
    exact neg_nonpos.mpr (matching_nonneg _ ((unflatten_width τ).le.trans hw))
  rw [LinearMap.comp_apply, he, map_sum]
  simp only [map_smul, smul_eq_mul]
  refine ⟨?_, hneg, ?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun τ _ => ?_).trans hb)
    rw [abs_mul, abs_of_nonneg (hc τ), mul_comm _ (c τ)]
    exact mul_le_mul_of_nonneg_left ((hab τ).trans (one_le_pow₀ one_le_two)) (hc τ)
  intro i j hne h
  refine abs_le.mpr ⟨hneg, small_of_narrow_nonpos hc (hb.trans hsize) f
      (fun τ => (le_abs_self _).trans (hab τ)) ?_⟩
  intro τ hτ hw
  exact (matching_zero hl _ ((unflatten_width τ).le.trans hw) hne
    (cube_support hc he h hτ)).le

end

end Collision
