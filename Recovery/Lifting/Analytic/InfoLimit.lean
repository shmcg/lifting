import Lifting.Analytic.InfoMarginal

/-! Eliminating the additive log-cardinality cost and treating null events. -/
noncomputable section
namespace Pointwise
open Balanced (Word)
open Balanced.Positive Arbitrary Real Finset
open scoped Classical BigOperators
variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ}
open Filter Topology

lemma remove_penalty (h D t a b : ℝ) (hh : 0 < h)
    (H : ∀ k : ℕ, t * ((k:ℝ) * h^(k-1) * a) ≤
      (k:ℝ) * h^(k-1) * b + 2 * (1 + D * log ((k:ℝ)+1)) * h^k) :
    t*a ≤ b := by
  have ht : Tendsto (fun k : ℕ => log ((k:ℝ)+1) / k) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp h₁
  have hr : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have he : Tendsto (fun k : ℕ => b + 2*h*((k:ℝ)⁻¹ + D * (log ((k:ℝ)+1)/k))) atTop (𝓝 b) := by
    simpa using ((hr.add (ht.const_mul D)).const_mul (2*h)).const_add b
  refine ge_of_tendsto he ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hd : 0 < (k:ℝ)*h^(k-1) := by positivity
  apply le_of_mul_le_mul_left _ hd
  apply le_trans (b := t * ((k:ℝ)*h^(k-1)*a)) (by ring_nf; exact le_rfl)
  refine (H k).trans_eq ?_
  have hu : h^k = h^(k-1)*h := by rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hu]
  field_simp

lemma on_null (G : Gadget X Y) (z : Word n) (M : (Fin n → X) → (Fin n → Y) → ℝ)
    (hm : ∀ x y, 0 ≤ M x y) (hz : profile G M z = 0) {c : Pattern n → ℝ}
    (hc : represents (profile G M) c) : price z c = 0 ∧ internal G z M = 0 := by
  have hs := (sum_eq_zero_iff_of_nonneg
      (fun s _ => mul_nonneg (hc.1 s) (cube_nn s z))).mp ((hc.2 z).symm.trans hz)
  have hn (x y) : 0 ≤ M x y * density G z x y :=
    mul_nonneg (hm x y) (prod_nonneg fun _ _ => G.dens_nonneg _ _ _)
  have h0 (x y) : M x y * density G z x y = 0 := by
    have ht := (expect_eq_zero_iff_of_nonneg (fun x _ => expect_nonneg
      fun y _ => hn x y)).mp hz x (mem_univ x)
    exact (expect_eq_zero_iff_of_nonneg (fun y _ => hn x y)).mp ht y (mem_univ y)
  constructor
  · exact sum_eq_zero fun s h => by rw [hs s h, mul_zero]
  rw [internal_eq]
  have he (x y) : M x y * incline (M x y) (rowMass G z M x) (colMass G z M y) *
      (∏ i, G.dens (z i) (x i) (y i)) = 0 := by
    rw [mul_right_comm]
    exact mul_eq_zero_of_left (h0 x y) _
  simp [profile, he]

end Pointwise
