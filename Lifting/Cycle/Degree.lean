module
public import Lifting.Cycle.Expansion
public import Lifting.FourBit.Algebra.Lifting

/-! # Degree filtration and simultaneous recovery of products -/

@[expose] public section
noncomputable section
namespace AlgebraicCycle
open Finset FourBit.Algebra Cslib.Communication.Lifting
variable {K N : Type*} [Field K] [DecidableEq N]

/-- Every product supported on fewer than d coordinates has degree below d,
even in characteristic two. -/
theorem prod_below (s : Finset N) (f : N → Bool → K) {d : ℕ} (hs : s.card < d) :
    below d (fun z => ∏ n ∈ s, f n (z n)) := by
  have eq : (fun z : Cube N => ∏ n ∈ s, f n (z n)) =
      ∑ t ∈ s.powerset, ((∏ i ∈ t, (f i true - f i false)) * ∏ i ∈ s \ t, f i true) •
        (fun z : Cube N => ∏ i ∈ t, ((bit (z i) : K) - 1)) := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    trans ∏ i ∈ s, ((f i true - f i false) * ((bit (z i) : K) - 1) + f i true)
    · apply prod_congr rfl
      intro i _
      cases z i <;> simp [bit]
    · rw [Finset.prod_add]
      apply sum_congr rfl
      intro t _
      rw [prod_mul_distrib]
      ring
  rw [eq]
  unfold below
  apply Submodule.sum_mem
  intro t ht
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨t, (card_le_card (mem_powerset.mp ht)).trans_lt hs, rfl⟩

variable [Fintype N]

/-- Converse to FourBit.Algebra.below.coefficients. -/
theorem below_eval {d : ℕ} (e : Finset N → K) (he : ∀ t, d ≤ t.card → e t = 0) :
    below d (evalMultilinear e) := by
  have heq : evalMultilinear e =
      ∑ t, (e t) • (fun z : Cube N => ∏ i ∈ t, (bit (z i) : K)) := by
    funext z
    simp only [evalMultilinear, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,bit]
  rw [heq]
  unfold below
  apply Submodule.sum_mem
  intro t _
  by_cases h : t.card < d
  · exact Submodule.smul_mem _ _ (prod_below t (fun _ b => (bit b : K)) h)
  · rw [he t (le_of_not_gt h),zero_smul]
    exact Submodule.zero_mem _

namespace Scheme
variable {X Y S A B T J : Type*} {g : X → Y → Bool} {l : ℝ}
  [Fintype S] [Fintype T] [Zero T] [DecidableEq T] [DecidableEq A] [DecidableEq B]
  [Fintype J]
variable (D : Scheme g K l S A B T)

theorem poly_below (s : N → S) (k : N → T) {d : ℕ} (h : (support k).card < d) :
    below d (D.poly s k) := by
  have eq : D.poly s k = fun z : Cube N => ∏ n ∈ support k, D.coef (s n) (k n) (z n) := by
    funext z
    unfold poly support
    rw [prod_filter]
    apply prod_congr rfl
    intro n _
    by_cases hn : k n = 0 <;> simp [hn, D.target]
  rw [eq]
  exact prod_below _ (fun n => D.coef (s n) (k n)) h

variable [Fintype X] [Fintype Y] [Nonempty S] [Fintype A] [Fintype B]

include D in
theorem recover_products (hl : 1 < l) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (u : J → (N → X) → K) (v : J → (N → Y) → K) :
    ∃ (a : (N → X) → K) (b : (N → Y) → K),
      (∀ z, profile g a b (fun _ _ => 1) z = 1) ∧
      ∀ j d, ¬ below d (profile g a b (fun x y => u j x * v j y)) →
        (w j)^2 * l ^ d ≤ (∑ j, w j)^2 := by
  obtain ⟨s,L,P,diag,off,bound⟩ := D.project hl w hw u v
  refine ⟨D.leftWeight s L,D.rightWeight s P,?_,?_⟩
  · intro z
    have h := D.expand s L P (fun _ => 1) (fun _ => 1) z
    have hp (k : N → T) : D.pairing s L P (fun _ => 1) (fun _ => 1) k =
        L (D.rows s k) * P (D.cols s k) := by
      change L (D.rows s k * 1) * P (D.cols s k * 1) = _
      rw [mul_one, mul_one]
    rw [sum_eq_single (0 : N → T)] at h
    · simpa [hp, diag, poly, D.target] using h
    · intro k _ hk
      rw [hp, off k hk, zero_mul]
    · simp
  · intro j d hdeg
    by_contra! h
    apply hdeg
    have eq : profile g (D.leftWeight s L) (D.rightWeight s P)
        (fun x y => u j x * v j y) = ∑ k, D.pairing s L P (u j) (v j) k • D.poly s k := by
      funext z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, D.expand]
    rw [eq]
    unfold below
    apply Submodule.sum_mem
    intro k _
    by_cases hz : D.pairing s L P (u j) (v j) k = 0
    · rw [hz,zero_smul]
      exact Submodule.zero_mem _
    apply Submodule.smul_mem
    apply D.poly_below
    by_contra! hle
    exact h.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl.le hle)
      (sq_nonneg _)).trans (bound j k hz))
end Scheme
end AlgebraicCycle
