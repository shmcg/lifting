import Lifting.Analytic.Protocol

/-! At a deterministic message only the receiver is charged. -/
noncomputable section
namespace Pointwise
open Balanced (Word)
open Arbitrary Real Finset
open scoped BigOperators Classical
variable {n : ℕ} {X Y : Type} [Fintype X] [Fintype Y] {M : Mat X Y n}

private lemma term {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * log b - a * log a ≤ b-a := by
  rcases ha.eq_or_lt with h|h
  · rw [← h]; linarith
  have k := Real.log_le_sub_one_of_pos (div_pos hb h)
  rw [log_div hb.ne' h.ne'] at k
  have j := mul_le_mul_of_nonneg_left k h.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ h.ne'] at j
  linarith

private def phi (a : ℝ) := a * log a

private lemma bitCost {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    phi (a+b) - (phi a + phi b) ≤ log 2 * (a+b) := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have e : a = 0 := by linarith
    have f : b = 0 := by linarith
    simp [phi,e,f]
  have ht : 0 < (a+b)/2 := by positivity
  have h₁ := term ha ht
  have h₂ := term hb ht
  rw [log_div h.ne' (by norm_num)] at h₁ h₂
  unfold phi
  linarith

lemma mass_nn (G : Gadget X Y) (z : Word n) (h : ∀ x y, 0 ≤ M x y) :
    0 ≤ profile G M z := by
  rw [profile_eq_fiber]
  exact expect_nonneg fun _ _ => h _ _

lemma colprofile (G : Gadget X Y) (z : Word n) (M : Mat X Y n) :
    (𝔼 y, colMass G z M y) = profile G M z := by
  unfold colMass profile
  rw [expect_comm]

lemma split_mass (G : Gadget X Y) (z : Word n) {U V : Mat X Y n}
    (h : ∀ x y, M x y = U x y + V x y) :
    profile G M z = profile G U z + profile G V z := by
  simp only [profile,h,add_mul,expect_add_distrib]

lemma split_cost (G : Gadget X Y) (z : Word n) {U V : Mat X Y n}
    (hu : ∀ x y, 0 ≤ U x y) (hv : ∀ x y, 0 ≤ V x y)
    (h : ∀ x y, M x y = U x y + V x y)
    (hl : (∀ x, (∀ y, U x y = 0) ∨ (∀ y, V x y = 0)) ∨
          (∀ y, (∀ x, U x y = 0) ∨ (∀ x, V x y = 0))) :
    internal G z U + internal G z V ≤ internal G z M + log 2 * profile G M z := by
  have row (x) : rowMass G z M x = rowMass G z U x + rowMass G z V x := by
    simp only [rowMass,h,add_mul,expect_add_distrib]
  have col (y) : colMass G z M y = colMass G z U y + colMass G z V y := by
    simp only [colMass,h,add_mul,expect_add_distrib]
  have part (x y) : phi (M x y) = phi (U x y) + phi (V x y) := by
    have dis : U x y = 0 ∨ V x y = 0 := by
      rcases hl with a|a
      · exact (a x).imp (fun j => j y) (fun j => j y)
      · exact (a y).imp (fun j => j x) (fun j => j x)
    rcases dis with e|e <;> simp [phi,h,e]
  have joint := split_mass G z part
  let R (D : Mat X Y n) := 𝔼 x, phi (rowMass G z D x)
  let S (D : Mat X Y n) := 𝔼 y, phi (colMass G z D y)
  change 2 * profile G (fun x y => phi (U x y)) z - R U - S U +
    (2 * profile G (fun x y => phi (V x y)) z - R V - S V) ≤
    2 * profile G (fun x y => phi (M x y)) z - R M - S M + _
  rcases hl with a|a
  · have hr : R M = R U + R V := by
      unfold R
      rw [← expect_add_distrib]
      refine expect_congr rfl fun x _ => ?_
      rw [row]
      rcases a x with e|e <;> simp [rowMass,phi,e]
    have hs : S M - (S U + S V) ≤ log 2 * profile G M z := by
      unfold S
      rw [← colprofile,← expect_add_distrib,← expect_sub_distrib,mul_expect]
      refine expect_le_expect fun y _ => ?_
      rw [col]
      exact bitCost
        (expect_nonneg fun x _ => mul_nonneg (hu x y) (prod_nonneg fun _ _ => G.dens_nonneg _ _ _))
        (expect_nonneg fun x _ => mul_nonneg (hv x y) (prod_nonneg fun _ _ => G.dens_nonneg _ _ _))
    linarith only [joint,hr,hs]
  · have hs : S M = S U + S V := by
      unfold S
      rw [← expect_add_distrib]
      refine expect_congr rfl fun y _ => ?_
      rw [col]
      rcases a y with e|e <;> simp [colMass,phi,e]
    have hr : R M - (R U + R V) ≤ log 2 * profile G M z := by
      unfold R
      change _ ≤ log 2 * (𝔼 x, rowMass G z M x)
      rw [← expect_add_distrib,← expect_sub_distrib,mul_expect]
      refine expect_le_expect fun x _ => ?_
      rw [row]
      exact bitCost
        (expect_nonneg fun y _ => mul_nonneg (hu x y) (prod_nonneg fun _ _ => G.dens_nonneg _ _ _))
        (expect_nonneg fun y _ => mul_nonneg (hv x y) (prod_nonneg fun _ _ => G.dens_nonneg _ _ _))
    linarith only [joint,hr,hs]

lemma internal_one (G : Gadget X Y) [Regular G] (z : Word n) :
    internal G z (fun _ _ => 1) = 0 := by
  have R (x) : rowMass G z (fun _ _ => 1) x = 1 := by
    simp only [rowMass,one_mul]
    rw [Balanced.Signed.tensorMean (fun i y => G.dens (z i) (x i) y)]
    simp [G.row]
  have S (y) : colMass G z (fun _ _ => 1) y = 1 := by
    simp only [colMass,one_mul]
    rw [Balanced.Signed.tensorMean (fun i x => G.dens (z i) x (y i))]
    simp [G.col]
  simp [internal,R,S,profile]

end Pointwise
