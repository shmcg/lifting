module
public import Lifting.Cycle.Graph

/-! # Exact constants and direct bounds for individual instances -/

@[expose] public section
noncomputable section
namespace AlgebraicCycle
open FourBit.Algebra Cslib.Communication Finset

/-- Characterize the real root used for the cycle base. -/
theorem ell_unique {l : ℝ} (hl : 1 < l) (he : l^15 = l^3 + 1) : l = ell := by
  have mono {x y : ℝ} (hx : 1 < x) (hlt : x < y) : x^15 - x^3 < y^15 - y^3 := by
    have h0 : 0 ≤ x := zero_le_one.trans hx.le
    have hp : 0 < x^12 - 1 := sub_pos.mpr (one_lt_pow₀ hx (by decide))
    calc
      _ = x^3 * (x^12 - 1) := by ring
      _ < y^3 * (y^12 - 1) :=
        mul_lt_mul_of_pos_of_nonneg' (pow_lt_pow_left₀ hlt h0 (by decide))
          (by gcongr) hp
          (pow_nonneg (h0.trans hlt.le) _)
      _ = _ := by ring
  rcases lt_trichotomy l ell with h|h|h
  · linarith [mono hl h,ell_eq]
  · exact h
  · linarith [mono ell_gt h,ell_eq]

variable {K X Y N A J : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype N]
    [DecidableEq N] [Fintype A] [Fintype J] {g : X → Y → Bool}

/-- The normalized product used by Recovered has matrix rank exactly one. -/
theorem normalized_rank_one {a : (N → X) → K} {c : (N → Y) → K}
    (hn : ∀ z, profile g a c (fun _ _ => 1) z = 1) : (Matrix.vecMulVec a c).rank = 1 := by
  apply le_antisymm (Matrix.rank_vecMulVec_le _ _)
  by_contra! h
  obtain ⟨u,v,huv⟩ := decompose (Matrix.vecMulVec a c)
  have hz (x y) : a x * c y = 0 := by
    rw [← Matrix.vecMulVec_apply, huv]
    exact sum_eq_zero fun i _ => (Nat.not_lt_zero i.val (by have := i.isLt; omega)).elim
  have eq : profile g a c (fun _ _ => 1) (fun _ => false) = 0 := by
    unfold profile
    exact sum_eq_zero fun x _ => sum_eq_zero fun y _ => by rw [← mul_assoc, hz, zero_mul]
  exact one_ne_zero ((hn _).symm.trans eq)

theorem cycle_rank_sum (hg : HasCycle g ∨ HasCycle (Function.swap g))
    {R : Cube N → A → Prop} {d : ℕ} (hd : hard K R d) (label : J → A)
    (M : J → Matrix (N → X) (N → Y) K)
    (norm : ∀ x y, ∑ j, M j x y = 1)
    (valid : ∀ j x y, M j x y ≠ 0 → R (word g x y) (label j)) :
    gamma ^ d ≤ ∑ j, ((M j).rank : ℝ) :=
  rank_sum hd label M norm valid (cycle_recovery hg _ (fun _ => zero_le_one) M)

theorem cycle_protocol_bound (hg : HasCycle g ∨ HasCycle (Function.swap g))
    {R : Cube N → A → Prop} {d : ℕ} (hd : hard K R d)
    (p : Protocol (N → X) (N → Y) A) (hp : ∀ x y, R (word g x y) (p.run x y)) :
    gamma ^ d ≤ (2 : ℝ) ^ p.depth := by
  obtain ⟨label,T,hn,hv,hr⟩ := protocol_tiles K p
  refine (cycle_rank_sum hg hd label T hn ?_).trans ?_
  · intro j x y hne
    rw [hv j x y hne]
    exact hp x y
  · exact_mod_cast hr

/-- The four-bit choice of marginal masses gives a strictly larger base. -/
theorem gamma_lt_selector_base {l : ℝ} (hl : 1 < l) (he : l^6 = l+1) : gamma < √l := by
  apply Real.sqrt_lt_sqrt (zero_lt_one.trans ell_gt).le
  have h3 : 1 < ell^3 := one_lt_pow₀ ell_gt (by decide)
  by_contra! h
  have h6 := pow_le_pow_left₀ (zero_lt_one.trans hl).le h 6
  have h9 : ell^3 ≤ ell^9 := pow_le_pow_right₀ ell_gt.le (by decide)
  nlinarith [ell_eq, mul_le_mul_of_nonneg_right (show 2 ≤ ell^6 by linarith)
    (show 0 ≤ ell^9 by linarith)]

end AlgebraicCycle
