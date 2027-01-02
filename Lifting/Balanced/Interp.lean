module

public import Lifting.Balanced.InterpPoint
public import Lifting.Balanced.SOSHoeffding

@[expose] public section

/-!
# Approximation in fourth mean on products

The proof uses real probability weights, allowed to vanish. Only best
squared errors for degree-bounded approximation are needed as inputs.
-/
noncomputable section
namespace Balanced.Swap
open Finset Balanced.Interp

private lemma degree_mono {Ω : Type} {n k d : ℕ} {f : (Fin n → Ω) → ℝ}
    (hkd : k ≤ d) (hf : DegreeLT k f) : DegreeLT d f := by
  induction hf with
  | zero => exact .zero
  | depends s hs f hh => exact .depends s (hs.trans_le hkd) f hh
  | add _ _ ha hb => exact .add ha hb
  | smul t _ h => exact .smul t h

private lemma series_degree {Ω : Type} {n N d : ℕ} {U : ℕ → (Fin n → Ω) → ℝ}
    (hu : ∀ k < N, DegreeLT (k+1) (U k)) (δ : ℝ) :
    DegreeLT d (fun w => ∑ k ∈ range N, Interp.coeff δ d k * U k w) := by
  suffices hh : ∀ s : Finset ℕ, s ⊆ range N →
      DegreeLT d (fun w => ∑ k ∈ s, Interp.coeff δ d k * U k w) from hh _ Subset.rfl
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp only [sum_empty]; exact .zero
  | @insert k s hk ih =>
    intro h
    rw [insert_subset_iff] at h
    simp only [sum_insert hk]
    apply DegreeLT.add _ (ih h.2)
    by_cases hkd : k < d
    · exact .smul _ (degree_mono hkd (hu k (mem_range.mp h.1)))
    · simp only [coeff_zero δ (le_of_not_gt hkd), zero_mul]
      exact .zero


/-- Dimension-free approximation in fourth mean from exponentially
decreasing best mean-square errors. All constants depend only on ν. -/
theorem fourth (ν : ℝ) (hν : 0 < ν) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {Ω I : Type} [Fintype Ω] [Fintype I] {n : ℕ} (law : Ω → ℝ),
      (∀ x, 0 ≤ law x) → (∑ x, law x) = 1 →
    ∀ (F : (Fin n → Ω) → I → ℝ) (B : ℝ), 1 ≤ B →
      (∀ w, ∑ i, (F w i)^2 ≤ 1) →
      (∀ k : ℕ, ∃ P : (Fin n → Ω) → I → ℝ,
        (∀ i, DegreeLT k (fun w => P w i)) ∧
        (∑ w, (∏ j, law (w j)) * ∑ i, (F w i - P w i)^2) ≤ B * Real.exp (-ν*k)) →
    ∀ d : ℕ, ∃ H : (Fin n → Ω) → I → ℝ,
      (∀ i, DegreeLT d (fun w => H w i)) ∧
      (∑ w, (∏ j, law (w j)) * (∑ i, (F w i - H w i)^2)^2) ≤
        C * B * Real.exp (-c*d) := by
  let δ := ν/16
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨hr,hr'⟩ := ratio_bounds hδ
  have h1 : 0 < (1 - ratio δ)⁻¹ := inv_pos.mpr (sub_pos.mpr hr')
  have hg := geom_pos hδ
  refine ⟨geom δ ^ 2 * ((1 - ratio δ)⁻¹)^4, -(4 * Real.log (ratio δ)), by positivity,
    neg_pos.mpr (mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg hr hr')), ?_⟩
  intro Ω I _ _ n law h0 hp F B hB hF he d
  obtain ⟨U,hd,hf,hu,hh⟩ := hoeffding law h0 hp F hF
  refine ⟨fun w i => ∑ k ∈ range (n+1), Interp.coeff δ d k * U k w i,
    fun i => series_degree (U:=fun k w => U k w i) (fun k hk => hd k hk i) δ, ?_⟩
  let μ (w : Fin n → Ω) := ∏ j, law (w j)
  have hm (w) : 0 ≤ μ w := prod_nonneg fun _ _ => h0 _
  have hu' (k : ℕ) (hk : k < n+1) :
      (∑ w, μ w * ∑ i, (U k w i)^2) ≤ B * Real.exp (-(16*δ)*k) := by
    obtain ⟨P,hP,hPe⟩ := he k
    rw [show 16*δ = ν by unfold δ; ring]
    exact (hh k hk P hP).trans hPe
  have hs := envelope_mean hm hδ (n+1) U (zero_le_one.trans hB) hu'
  let R := ratio δ ^ d * (1 - ratio δ)⁻¹
  have hx : (ratio δ ^ d)^4 = Real.exp (- -(4 * Real.log (ratio δ)) * d) := by
    rw [neg_neg, ← pow_mul, ← Real.exp_log hr] -- simplify powers on the left
    simp only [Real.log_exp, ← Real.exp_natCast_mul, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    ring


  calc
    _ ≤ ∑ w, μ w * ((envelope δ (n+1) (fun k => U k w))^2 * R^4) := by
      refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (hm w)
      have h := pointwise (U:=fun k => U k w) hδ (hu w) d
      simp_rw [hf] at h
      exact h
    _ = (∑ w, μ w * (envelope δ (n+1) (fun k => U k w))^2) * R^4 := by
      simp only [sum_mul, mul_assoc]
    _ ≤ geom δ ^ 2 * B * R^4 := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by unfold R; rw [mul_pow _ _ 4, hx]; ring

end Balanced.Swap

