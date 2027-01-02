import Lifting.Strengthening.CliqueModel
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-! Affine Farkas lemma by induction on inequalities. At a strict point for
the last inequality, the multiplier can be chosen between all lower and
upper ratio bounds. If there is no strict point, restrict to its zero set
and lift a certificate across that hyperplane. The argument handles
arbitrary free equations and does not assume a strictly feasible LP. -/
noncomputable section
namespace CliqueLP
namespace Eliminate
open AffineMap Finset
variable {p r : ℕ}
abbrev Space (p : ℕ) := Fin p → ℝ

def LinearOnLines (f : Space p → ℝ) := ∀ x y (t : ℝ),
  f (lineMap x y t) = (1-t)*f x + t*f y

def ClosedOnLines (H : Space p → Prop) := ∀ x y, H x → H y → ∀ t : ℝ,
  H (lineMap x y t)

def Feas (H : Space p → Prop) (A : Fin r → Space p → ℝ) (x : Space p) :=
  H x ∧ ∀ i, 0 ≤ A i x

variable {A : Fin r → Space p → ℝ} {H : Space p → Prop} {f g : Space p → ℝ}

lemma strict (hH : ClosedOnLines H) (hA : ∀ i, LinearOnLines (A i))
    (hf : LinearOnLines f) (hg : LinearOnLines g)
    (hv : ∀ x, Feas H A x → 0 ≤ g x → 0 ≤ f x)
    (hs : ∃ x, Feas H A x ∧ 0 < g x) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ x, Feas H A x → 0 ≤ f x - a*g x := by
  let S := {b : ℝ | b = 0 ∨ ∃ x, Feas H A x ∧ g x < 0 ∧ b = f x / g x}
  have h0 : (0:ℝ) ∈ S := Or.inl rfl
  have bound (y : Space p) (hy : Feas H A y) (hgy : 0 < g y) :
      f y / g y ∈ upperBounds S := by
    intro b hb
    rcases hb with rfl | ⟨x,hx,hgx,rfl⟩
    · exact div_nonneg (hv y hy hgy.le) hgy.le
    have hp : 0 < g y - g x := by linarith
    let t := -g x / (g y - g x)
    have ht : 0 ≤ t := div_nonneg (by linarith) hp.le
    have ht' : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
    have hxy : Feas H A (lineMap x y t) := by
      refine ⟨hH x y hx.1 hy.1 t,?_⟩
      intro i
      rw [hA i]
      exact add_nonneg (mul_nonneg ht' (hx.2 i)) (mul_nonneg ht (hy.2 i))
    have hgz : g (lineMap x y t) = 0 := by
      rw [hg]
      unfold t
      field_simp
      ring
    have hz := hv _ hxy hgz.ge
    rw [hf] at hz
    unfold t at hz
    field_simp at hz
    rw [div_le_iff_of_neg hgx, div_mul_eq_mul_div, div_le_iff₀ hgy]
    linarith
  obtain ⟨y,hy,hgy⟩ := hs
  have hbd : BddAbove S := ⟨_, bound y hy hgy⟩
  refine ⟨sSup S,le_csSup hbd h0,?_⟩
  intro x hx
  rcases lt_trichotomy (g x) 0 with h|h|h
  · exact sub_nonneg.mpr ((div_le_iff_of_neg h).mp
      (le_csSup hbd (show f x/g x ∈ S from Or.inr ⟨x,hx,h,rfl⟩)))
  · simpa [h] using hv x hx h.ge
  · exact sub_nonneg.mpr ((le_div_iff₀ h).mp (csSup_le ⟨_,h0⟩ (bound x hx h)))

/-- A function vanishing on a nonempty affine hyperplane is a scalar
multiple of its defining function, on the original affine space. -/
lemma proportional (hH : ClosedOnLines H)
    (hf : LinearOnLines f) (hg : LinearOnLines g)
    (hv : ∀ x, H x → g x = 0 → f x = 0) (hz : ∃ z, H z ∧ g z = 0) :
    ∃ a : ℝ, ∀ x, H x → f x = a*g x := by
  by_cases he : ∃ y, H y ∧ g y ≠ 0
  · obtain ⟨y,hy,hgy⟩ := he
    refine ⟨f y / g y,?_⟩
    intro x hx
    obtain ⟨z,hz,hgz⟩ := hz
    obtain ⟨u, hu, hgu, hfu, h⟩ :
        ∃ u, H u ∧ g u ≠ 0 ∧ f u / g u = f y / g y ∧ g x ≠ g u := by
      by_cases h : g x = g y
      · refine ⟨lineMap z y (2:ℝ), hH z y hz hy _, ?_, ?_, ?_⟩
        · rw [hg,hgz]; simpa using hgy
        · rw [hg,hf,hgz,hv z hz hgz]; field_simp; ring
        · rw [hg,hgz,h]; intro he; apply hgy; linarith
      · exact ⟨y,hy,hgy,rfl,h⟩
    rw [← hfu]
    let t := -g x / (g u - g x)
    have hne : g u - g x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have he0 : g (lineMap x u t) = 0 := by
      rw [hg]; unfold t; field_simp; ring
    have h0 := hv _ (hH x u hx hu t) he0
    rw [hf] at h0
    unfold t at h0
    field_simp at h0 ⊢
    linarith
  · refine ⟨0,?_⟩
    intro x hx
    rw [hv x hx (by by_contra h; exact he ⟨x,hx,h⟩),zero_mul]


lemma sub_combination (hf : LinearOnLines f) (hA : ∀ i, LinearOnLines (A i))
    (b : ℝ) (w : Fin r → ℝ) :
    LinearOnLines (fun x => f x - (b + ∑ i, w i * A i x)) := by
  intro x y t
  have he (i : Fin r) : w i * A i (lineMap x y t) =
      (1-t) * (w i * A i x) + t * (w i * A i y) := by
    rw [hA i]
    ring
  simp only [hf x y t,he,sum_add_distrib, ← mul_sum]
  ring

theorem certificate (hH : ClosedOnLines H) (hA : ∀ i, LinearOnLines (A i))
    (hf : LinearOnLines f)
    (hp : ∃ x, Feas H A x) (hv : ∀ x, Feas H A x → 0 ≤ f x) :
    ∃ (w : Fin r → ℝ) (b : ℝ), (∀ i, 0 ≤ w i) ∧ 0 ≤ b ∧
      ∀ x, H x → f x = b + ∑ i, w i * A i x := by
  induction r generalizing f H with
  | zero =>
    obtain ⟨x,hx⟩ := hp
    refine ⟨fun _ => 0,f x,fun _ => le_rfl,hv x hx,?_⟩
    intro y hy
    simp only [zero_mul,sum_const_zero,add_zero]
    by_contra he
    let t := (f y+1) / (f y - f x)
    have hne := sub_ne_zero.mpr he
    have hl : f (lineMap y x t) = -1 := by
      rw [hf]; unfold t; field_simp; ring
    have hn := hv _ ⟨hH y x hy hx.1 t, fun i => Fin.elim0 i⟩
    linarith
  | succ r ih =>
    let g := A 0
    let B (i : Fin r) := A i.succ
    have hg : LinearOnLines g := hA _
    have hB : ∀ i, LinearOnLines (B i) := fun i => hA _
    obtain ⟨x₀,hx₀⟩ := hp
    have h₀ : Feas H B x₀ := ⟨hx₀.1,fun i => hx₀.2 _⟩
    have hv' (x) (hx : Feas H B x) (hgx : 0 ≤ g x) : 0 ≤ f x := by
      refine hv x ⟨hx.1,?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact hgx
      | succ i => exact hx.2 i
    have hw : ∃ a : ℝ, 0 ≤ a ∧ ∀ x, Feas H B x → 0 ≤ f x - a*g x := by
      by_cases hs : ∃ x, Feas H B x ∧ 0 < g x
      · exact strict hH hB hf hg hv' hs
      have hneg (x) (hx : Feas H B x) : g x ≤ 0 :=
        le_of_not_gt (fun h => hs ⟨x,hx,h⟩)
      have hz : g x₀ = 0 := le_antisymm (hneg _ h₀) (hx₀.2 0)
      let J := fun x => H x ∧ g x = 0
      have hJ : ClosedOnLines J := by
        intro x y hx hy t
        refine ⟨hH x y hx.1 hy.1 t,?_⟩
        rw [hg,hx.2,hy.2]; ring
      obtain ⟨w,b,hw,hb,he⟩ := ih hJ hB hf
        ⟨x₀,⟨hx₀.1,hz⟩,h₀.2⟩ (fun x hx => hv' x ⟨hx.1.1,hx.2⟩ hx.1.2.ge)
      obtain ⟨a,ha⟩ := proportional hH (sub_combination hf hB b w) hg
        (fun x hx hx' => sub_eq_zero.mpr (he x ⟨hx,hx'⟩)) ⟨x₀,hx₀.1,hz⟩
      refine ⟨max a 0,le_max_right _ _,?_⟩
      intro x hx
      have hwx : 0 ≤ b + ∑ i, w i * B i x := add_nonneg hb (sum_nonneg (fun i _ => mul_nonneg (hw i) (hx.2 i)))
      have hm := mul_le_mul_of_nonpos_right (le_max_left a 0) (hneg x hx)
      linarith [ha x hx.1]
    obtain ⟨a,ha,hw⟩ := hw
    have hf' : LinearOnLines (fun x => f x - a*g x) := by
      intro x y t
      simp only [hf x y t,hg x y t]
      ring
    obtain ⟨w,b,hw',hb,he⟩ := ih hH hB hf' ⟨x₀,h₀⟩ hw
    refine ⟨Fin.cons a w,b,?_,hb,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ i => simpa using hw' i
    · intro x hx
      simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
      have h := he x hx
      unfold B g at h
      linarith

end Eliminate

open AffineMap Finset Eliminate

/-- Affine Farkas for a common LP including arbitrary free equations. -/
theorem farkas {p e r : ℕ}
    (A : (Fin p → ℝ) →ᵃ[ℝ] (Fin r → ℝ))
    (eqn : (Fin p → ℝ) →ᵃ[ℝ] (Fin e → ℝ))
    (L : (Fin p → ℝ) →ᵃ[ℝ] ℝ) (c : ℝ)
    (hpt : ∃ x, eqn x = 0 ∧ ∀ i, 0 ≤ A x i)
    (h : ∀ x, eqn x = 0 → (∀ i, 0 ≤ A x i) → L x ≤ c) :
    ∃ (w : Fin r → ℝ) (b : ℝ), (∀ i, 0 ≤ w i) ∧ 0 ≤ b ∧
      ∀ x, eqn x = 0 → c - L x = b + ∑ i, w i * A x i := by
  refine certificate (H := fun x => eqn x = 0) (A := fun i x => A x i)
    (f := fun x => c - L x) ?_ ?_ ?_ hpt (fun x hx => sub_nonneg.mpr (h x hx.1 hx.2))
  · intro x y hx hy t
    rw [eqn.apply_lineMap,lineMap_apply_module,hx,hy,smul_zero,smul_zero,add_zero]
  · intro i x y t
    dsimp only
    rw [A.apply_lineMap,lineMap_apply_module]
    rfl
  · intro x y t
    simp only [L.apply_lineMap,lineMap_apply_ring]
    ring

end CliqueLP
