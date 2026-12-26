import PCProof.PCRemoval

/-!
# Finite recoupling for the removal estimate

At an intermediate word w take the product of the two conditional laws.
This preserves both endpoint marginals. The entropy cost is controlled by
the two divergences on adjacent pairs, less the divergence at w itself.
-/
namespace PCAll.Removal
open Finset Real
open scoped Classical
noncomputable section
variable {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W]

private theorem exists_pos_of_sum_pos {f : W → ℝ} (h : 0 < ∑ w, f w) :
    ∃ w ∈ (univ : Finset W), 0 < f w := by
  by_contra! he
  exact h.not_ge (sum_nonpos he)

def term (u v : ℝ) := u * log (u/v)

/-- Finite log-sum, allowing superfluous reference mass. -/
theorem log_sum (u v : W → ℝ) (hu : ∀ w, 0 ≤ u w) (hv : ∀ w, 0 ≤ v w)
    (hs : ∀ w, 0 < u w → 0 < v w) {m : ℝ} (hm : ∑ w, v w ≤ m) :
    term (∑ w, u w) m ≤ ∑ w, term (u w) (v w) := by
  let k := ∑ w, u w
  have hk : 0 ≤ k := sum_nonneg fun w _ => hu w
  rcases hk.eq_or_lt with h|h
  · have he : ∀ w, u w = 0 := fun w =>
      le_antisymm ((single_le_sum (f := u) (fun i _ => hu i) (mem_univ w)).trans h.ge) (hu w)
    simp [he, term]
  have hm' : 0 < m := by
    obtain ⟨w, _, hw⟩ := exists_pos_of_sum_pos h
    exact (hs w hw).trans_le
      ((single_le_sum (f := v) (fun i _ => hv i) (mem_univ w)).trans hm)
  have H (w : W) : u w * log (k/m) + u w - k/m * v w ≤ term (u w) (v w) := by
    rcases (hu w).eq_or_lt with hw|hw
    · have hw' := hv w
      simp only [term, ← hw, zero_mul, add_zero, zero_sub]
      exact neg_nonpos.mpr (by positivity)
    have hp := hs w hw
    have hl := Real.log_le_sub_one_of_pos (show 0 < k/m * (v w/u w) by positivity)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div hp.ne' hw.ne'] at hl
    have ha := mul_le_mul_of_nonneg_left hl hw.le
    rw [mul_sub, show u w * (k/m * (v w/u w)) = k/m * v w by field_simp] at ha
    unfold term
    rw [Real.log_div hw.ne' hp.ne']
    linarith
  have ht := sum_le_sum (s := univ) (fun w _ => H w)
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum] at ht
  apply le_trans _ ht
  change k * log (k/m) ≤ k * log (k/m) + k - k/m * ∑ w, v w
  have hb := mul_le_mul_of_nonneg_left hm (show 0 ≤ k/m by positivity)
  rw [div_mul_cancel₀ _ hm'.ne'] at hb
  linarith

variable {μ : X → ℝ} {ν : Y → ℝ} {g : X → Y → ℝ}

/-- Intermediate left and right joint masses u,v with common marginal k.
Their reference masses are a,b with common marginal m. It suffices to
dominate the resulting reference product by g on the endpoint domain. -/
structure Bridge (C : Packing μ ν g) (W : Type) [Fintype W] where
  u : W → X → ℝ
  v : W → Y → ℝ
  k : W → ℝ
  a : W → X → ℝ
  b : W → Y → ℝ
  m : W → ℝ
  un : ∀ w x, 0 ≤ u w x
  vn : ∀ w y, 0 ≤ v w y
  an : ∀ w x, 0 ≤ a w x
  bn : ∀ w y, 0 ≤ b w y
  mn : ∀ w, 0 ≤ m w
  us : ∀ w x, 0 < u w x → 0 < a w x
  vs : ∀ w y, 0 < v w y → 0 < b w y
  ks : ∀ w, 0 < k w → 0 < m w
  uk : ∀ w, ∑ x, u w x = k w
  vk : ∀ w, ∑ y, v w y = k w
  ux : ∀ x, ∑ w, u w x = ∑ y, C.f x y
  vy : ∀ y, ∑ w, v w y = ∑ x, C.f x y
  mt : ∑ w, m w ≤ 1
  ref : ∀ x y, ∑ w, a w x * b w y / m w ≤ g x y

namespace Bridge
variable {C : Packing μ ν g} (T : Bridge C W)

def joint (w : W) (x : X) (y : Y) := T.u w x * T.v w y / T.k w

theorem uk_le (w : W) (x : X) : T.u w x ≤ T.k w :=
  (single_le_sum (f := T.u w) (fun _ _ => T.un _ _) (mem_univ x)).trans_eq (T.uk w)

theorem vk_le (w : W) (y : Y) : T.v w y ≤ T.k w :=
  (single_le_sum (f := T.v w) (fun _ _ => T.vn _ _) (mem_univ y)).trans_eq (T.vk w)

theorem kn (w : W) : 0 ≤ T.k w := by
  rw [← T.uk w]
  exact sum_nonneg fun x _ => T.un w x

theorem jn (w : W) (x : X) (y : Y) : 0 ≤ T.joint w x y :=
  div_nonneg (mul_nonneg (T.un w x) (T.vn w y)) (T.kn w)

theorem jx (w : W) (x : X) : ∑ y, T.joint w x y = T.u w x := by
  unfold joint
  rw [← sum_div, ← mul_sum, T.vk]
  rcases (T.kn w).eq_or_lt with h|h
  · simp [← h, le_antisymm ((T.uk_le w x).trans h.ge) (T.un w x)]
  exact mul_div_cancel_right₀ _ h.ne'

theorem jy (w : W) (y : Y) : ∑ x, T.joint w x y = T.v w y := by
  unfold joint
  rw [← sum_div, ← sum_mul, T.uk, mul_comm]
  rcases (T.kn w).eq_or_lt with h|h
  · simp [← h, le_antisymm ((T.vk_le w y).trans h.ge) (T.vn w y)]
  exact mul_div_cancel_right₀ _ h.ne'

theorem js (w : W) (x : X) (y : Y) (h : 0 < T.joint w x y) :
    0 < T.a w x * T.b w y / T.m w := by
  have hx : 0 < T.u w x := by
    by_contra! he
    simp [joint, le_antisymm he (T.un _ _)] at h
  have hy : 0 < T.v w y := by
    by_contra! he
    simp [joint, le_antisymm he (T.vn _ _)] at h
  exact div_pos (mul_pos (T.us _ _ hx) (T.vs _ _ hy)) (T.ks w (hx.trans_le (T.uk_le w x)))

theorem row_eq (x : X) : ∑ y, ∑ w, T.joint w x y = ∑ y, C.f x y := by
  rw [sum_comm]
  simp_rw [T.jx]
  exact T.ux x

theorem col_eq (y : Y) : ∑ x, ∑ w, T.joint w x y = ∑ x, C.f x y := by
  rw [sum_comm]
  simp_rw [T.jy]
  exact T.vy y

def recouple : Packing μ ν g where
  f x y := ∑ w, T.joint w x y
  nn x y := sum_nonneg fun w _ => T.jn w x y
  supported x y h := by
    obtain ⟨w, _, hw⟩ := exists_pos_of_sum_pos h
    exact (T.js w x y hw).trans_le
      ((single_le_sum (f := fun w => T.a w x * T.b w y / T.m w)
        (fun i _ => div_nonneg (mul_nonneg (T.an i x) (T.bn i y)) (T.mn i))
        (mem_univ w)).trans (T.ref x y))
  row x := (T.row_eq x).trans_le (C.row x)
  col y := (T.col_eq y).trans_le (C.col y)

theorem mass_eq : T.recouple.mass = C.mass :=
  sum_congr rfl (fun x _ => T.row_eq x)

private theorem term_split (w : W) (x : X) (y : Y) :
    term (T.joint w x y) (T.a w x * T.b w y / T.m w) =
    T.joint w x y * log (T.u w x / T.a w x) +
    T.joint w x y * log (T.v w y / T.b w y) -
    T.joint w x y * log (T.k w / T.m w) := by
  rcases (T.un w x).eq_or_lt with hx|hx
  · simp [joint, term, ←hx]
  rcases (T.vn w y).eq_or_lt with hy|hy
  · simp [joint, term, ←hy]
  have hu := T.us w x hx
  have hv := T.vs w y hy
  have hk := hx.trans_le (T.uk_le w x)
  have hm := T.ks w hk
  unfold term joint
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_div (mul_pos hx hy).ne' hk.ne', Real.log_div (mul_pos hu hv).ne' hm.ne',
    Real.log_mul hx.ne' hy.ne', Real.log_mul hu.ne' hv.ne',
    Real.log_div hx.ne' hu.ne', Real.log_div hy.ne' hv.ne', Real.log_div hk.ne' hm.ne']
  ring

private theorem term_sum (w : W) :
    (∑ x, ∑ y, term (T.joint w x y) (T.a w x * T.b w y / T.m w)) =
    (∑ x, term (T.u w x) (T.a w x)) +
    (∑ y, term (T.v w y) (T.b w y)) - term (T.k w) (T.m w) := by
  simp_rw [T.term_split, sum_sub_distrib, sum_add_distrib]
  congr 1
  · congr 1
    · simp_rw [← sum_mul, T.jx, term]
    · rw [sum_comm]
      simp_rw [← sum_mul, T.jy, term]
  · simp_rw [← sum_mul, T.jx, T.uk, term]

theorem entropy_le :
    T.recouple.entropy ≤
      (∑ w, ∑ x, term (T.u w x) (T.a w x)) +
      (∑ w, ∑ y, term (T.v w y) (T.b w y)) - ∑ w, term (T.k w) (T.m w) := by
  calc
    _ ≤ ∑ x, ∑ y, ∑ w, term (T.joint w x y) (T.a w x * T.b w y / T.m w) := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      exact log_sum _ _ (fun w => T.jn w x y)
        (fun w => div_nonneg (mul_nonneg (T.an w x) (T.bn w y)) (T.mn w))
        (fun w => T.js w x y) (T.ref x y)
    _ = ∑ w, ∑ x, ∑ y, term (T.joint w x y) (T.a w x * T.b w y / T.m w) := by
      rw [sum_comm (s := (univ : Finset W))]
      exact sum_congr rfl fun x _ => sum_comm
    _ = _ := by simp_rw [T.term_sum, sum_sub_distrib, sum_add_distrib]

theorem middle_le : C.mass * log C.mass ≤ ∑ w, term (T.k w) (T.m w) := by
  have hk : ∑ w, T.k w = C.mass := by
    simp_rw [← T.uk]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => T.ux x
  have h := log_sum _ _ T.kn T.mn T.ks T.mt
  rw [hk, term, div_one] at h
  exact h

/-- The two adjacent-pair entropy bounds needed to halve excess. The
entropy of a subprobability is unnormalized and can be negative. -/
theorem halves
    (hl : (∑ w, ∑ x, term (T.u w x) (T.a w x)) ≤ C.entropy / 4)
    (hr : (∑ w, ∑ y, term (T.v w y) (T.b w y)) ≤ C.entropy / 4) :
    T.recouple.excess ≤ C.excess / 2 := by
  unfold Packing.excess
  rw [T.mass_eq]
  linarith only [hl, hr, T.entropy_le, T.middle_le]

end Bridge

theorem removal_of_bridges (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (hg : ∀ x y, 0 ≤ g x y)
    (h : ∀ C : Packing μ ν g, 0 < C.mass → ∃ T : Bridge C W,
      (∑ w, ∑ x, term (T.u w x) (T.a w x)) ≤ C.entropy / 4 ∧
      (∑ w, ∑ y, term (T.v w y) (T.b w y)) ≤ C.entropy / 4) :
    ∃ L : Finset X, ∃ M : Finset Y, (∀ x y, 0 < g x y → x ∈ L ∨ y ∈ M) ∧
      ((∑ x ∈ L, μ x) + (∑ y ∈ M, ν y))^3 ≤ 8 * ∑ x, ∑ y, g x y := by
  apply removal hμ hν hg
  intro C hm
  obtain ⟨T, hl, hr⟩ := h C hm
  exact ⟨T.recouple, T.mass_eq, T.halves hl hr⟩

end
end PCAll.Removal
