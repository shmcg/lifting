import Lifting.Analytic.InfoDefs

/-! The least unnormalized width on a fixed word. The finite-dimensional
optimization uses one variable per pattern, including unused patterns. -/
noncomputable section
namespace Pointwise
open Balanced (Word)
open Balanced.Positive Arbitrary Real Finset
open scoped Classical BigOperators
variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ}

def represents (f : Word n → ℝ) (c : Pattern n → ℝ) : Prop :=
  (∀ s, 0 ≤ c s) ∧ ∀ w, f w = ∑ s, c s * cube s w

def price (z : Word n) (c : Pattern n → ℝ) : ℝ :=
  ∑ s, (width s : ℝ) * (c s * cube s z)

lemma compress {I : Type} [Fintype I] (s : I → Pattern n) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ c : Pattern n → ℝ, (∀ t, 0 ≤ c t) ∧
      ∀ d : Pattern n → ℝ, (∑ t, c t * d t) = ∑ i, a i * d (s i) := by
  refine ⟨fun t => ∑ i with s i = t, a i, fun _ => sum_nonneg fun i _ => ha i, ?_⟩
  intro d
  rw [← sum_fiberwise univ s (fun i => a i * d (s i))]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

lemma representable {f : Word n → ℝ} {γ C : ℝ} (E : Expansion γ C f) :
    ∃ c, represents f c := by
  let := E.fin
  obtain ⟨c,hc,h⟩ := compress E.s E.c E.nn
  exact ⟨c,hc,fun w => (E.eq w).trans (h (fun t => cube t w)).symm⟩

private def filling (s : Pattern n) : Word n := fun i => (s i).getD false

private lemma rep_bd {f : Word n → ℝ} {c : Pattern n → ℝ} (hc : represents f c)
    (s : Pattern n) : c s ≤ f (filling s) := by
  have h : cube s (filling s) = 1 := by
    refine prod_eq_one fun i _ => ?_
    cases he : s i <;> simp [filling,he,lit]
  rw [hc.2, ← mul_one (c s), ← h]
  exact single_le_sum (f := fun t => c t * cube t (filling s))
    (fun t _ => mul_nonneg (hc.1 t) (cube_nn _ _)) (mem_univ _)

lemma optimal {f : Word n → ℝ} (z : Word n) (hf : ∃ c, represents f c) :
    ∃ c, represents f c ∧ ∀ b, represents f b → price z c ≤ price z b := by
  let T : (Pattern n → ℝ) → Word n → ℝ := fun c w => ∑ s, c s * cube s w
  have ht : Continuous T := continuous_pi fun w =>
    continuous_finsetSum _ fun s _ => (continuous_apply s).mul continuous_const
  have hp : Continuous (price z) := continuous_finsetSum _ fun s _ =>
    continuous_const.mul ((continuous_apply s).mul continuous_const)
  let B : Set (Pattern n → ℝ) := Set.Icc 0 (fun s => f (filling s))
  have hB : IsCompact B := isCompact_Icc
  let A := B ∩ {c | f = T c}
  have hA : IsCompact A := hB.inter_right (isClosed_eq continuous_const ht)
  have hi (c : Pattern n → ℝ) (hc : represents f c) : c ∈ A :=
    ⟨⟨hc.1, rep_bd hc⟩,funext hc.2⟩
  obtain ⟨b,hb⟩ := hf
  obtain ⟨c,hc,h⟩ := hA.exists_isMinOn ⟨b,hi b hb⟩ hp.continuousOn
  exact ⟨c,⟨hc.1.1,congrFun (show f = T c from hc.2)⟩,fun d hd => h (hi d hd)⟩

lemma optimal_scale {f : Word n → ℝ} {z : Word n} {c : Pattern n → ℝ}
    (ho : ∀ b, represents f b → price z c ≤ price z b)
    {I : Type} [Fintype I] (s : I → Pattern n) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) {r : ℝ} (hr : 0 < r)
    (he : ∀ w, f w * r = ∑ i, a i * cube (s i) w) :
    price z c * r ≤ ∑ i, (width (s i) : ℝ) * (a i * cube (s i) z) := by
  obtain ⟨b,hb,h⟩ := compress s a ha
  have h₁ : represents f (fun t => b t / r) := by
    refine ⟨fun t => div_nonneg (hb _) hr.le, fun w => ?_⟩
    simp_rw [div_mul_eq_mul_div, ← sum_div, h (fun t => cube t w)]
    exact (eq_div_iff hr.ne').mpr (he w)
  refine (mul_le_mul_of_nonneg_right (ho _ h₁) hr.le).trans_eq ?_
  rw [price, sum_mul, ← show ∑ t, b t * ((width t : ℝ) * cube t z) =
    ∑ i, (width (s i) : ℝ) * (a i * cube (s i) z) from by
      rw [h (fun t => (width t : ℝ) * cube t z)]
      exact sum_congr rfl fun i _ => by ring]
  exact sum_congr rfl fun t _ => by field_simp

end Pointwise
