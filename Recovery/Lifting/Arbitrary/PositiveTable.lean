import Lifting.Arbitrary.LowPositive
import Lifting.Arbitrary.PositiveMatrix

/-! The two positive statements in Theorem 1. Quantifying over all nonnegative
factorizations of length r covers any matrix of nonnegative rank r, including
the zero matrix. The converse in each case tests only Boolean rectangles. -/

noncomputable section
namespace Arbitrary
open Finset Balanced.Positive
open Balanced (fourier)
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- One exact expansion whose weighted cost is bounded at every word. -/
def ExactTable (G : Gadget X Y) (p γ : ℝ) : Prop :=
  ∀ (n r : ℕ) (M : (Fin n → X) → (Fin n → Y) → ℝ)
    (u : Fin r → (Fin n → X) → ℝ) (v : Fin r → (Fin n → Y) → ℝ),
    (∀ i x, 0 ≤ u i x) → (∀ i y, 0 ≤ v i y) →
    (∀ x y, M x y = ∑ i, u i x * v i y) →
    Nonempty (Expansion γ ((r : ℝ)^(1-1/p) * Positive.entryNorm p M) (profile G M))

/-- The conical row of the table with an arbitrary upper bound L on entries. -/
def ConicalTable (G : Gadget X Y) (C c : ℝ) : Prop :=
  ∀ (n r d : ℕ), 1 ≤ d → ∀ (M : (Fin n → X) → (Fin n → Y) → ℝ)
    (u : Fin r → (Fin n → X) → ℝ) (v : Fin r → (Fin n → Y) → ℝ),
    (∀ i x, 0 ≤ u i x) → (∀ i y, 0 ≤ v i y) →
    (∀ x y, M x y = ∑ i, u i x * v i y) →
    ∀ L : ℝ, 0 ≤ L → (∀ x y, M x y ≤ L) →
    ∃ q, Conical d q ∧ (∑ s, |fourier (fun z => profile G M z - q z) s|) ≤
      C * Real.exp (-c * (d : ℝ)) * ((r : ℝ) * L)

variable {G : Gadget X Y} {p γ r B C c : ℝ}

theorem exactTable_of_positive (hp : 1 < p) (H : PositiveRecovery G γ p) :
    ExactTable G p γ := by
  intro n r M u v hu hv h
  simpa only [Fintype.card_fin] using Positive.matrix_expansion hp H M u v hu hv h

private lemma rank_factor_le (hp : 1 < p) (m : ℕ) :
    (m : ℝ) ^ (1-1/p) ≤ (m : ℝ) := by
  have hp' : 0 < p := by linarith
  by_cases hm : m = 0
  · have ht : 0 < 1 - 1/p := sub_pos.mpr ((div_lt_one hp').mpr hp)
    rw [hm, Nat.cast_zero, Real.zero_rpow ht.ne']
  exact Real.rpow_le_self_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm) (sub_le_self _ (by positivity))

variable [Nonempty X] [Nonempty Y]

private lemma norm_le (hp : 1 < p) (M : X → Y → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hm : ∀ x y, |M x y| ≤ L) :
    Positive.entryNorm p M ≤ L := by
  have hp' : 0 < p := by linarith
  have h : (𝔼 x, 𝔼 y, |M x y| ^ p) ≤ L ^ p := by
    refine expect_le univ_nonempty fun x _ => expect_le univ_nonempty fun y _ => ?_
    exact Real.rpow_le_rpow (abs_nonneg _) (hm x y) hp'.le
  refine (Real.rpow_le_rpow (expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    Real.rpow_nonneg (abs_nonneg _) _) h (show 0 ≤ 1 / p by positivity)).trans_eq ?_
  rw [← Real.rpow_mul hL, mul_one_div_cancel hp'.ne', Real.rpow_one]

theorem conicalTable_of_conical (hp : 1 < p) (hr : 1 < r) (hB : 0 < B)
    (H : ConicalRecovery G r p B) : ConicalTable G B (Real.log r) := by
  intro n m d _ M u v hu hv h L hL hM
  obtain ⟨q,hq,he⟩ := Positive.matrix_conical hp hr hB H d M u v hu hv h
  refine ⟨q,hq,he.trans ?_⟩
  have hr' : 0 < r := by linarith
  rw [Fintype.card_fin, neg_mul, Real.exp_neg, mul_comm (Real.log r),
    Real.exp_natCast_mul, Real.exp_log hr', ← div_eq_mul_inv]
  have hn : 0 ≤ Positive.entryNorm p M := Real.rpow_nonneg
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _
  refine mul_le_mul_of_nonneg_left (mul_le_mul (rank_factor_le hp m)
    (norm_le hp M hL ?_) hn (Nat.cast_nonneg m)) (by positivity)
  intro x y
  have hnn : 0 ≤ M x y := by
    rw [h]
    exact sum_nonneg fun i _ => mul_nonneg (hu i x) (hv i y)
  rw [abs_of_nonneg hnn]
  exact hM x y

theorem low_of_exactTable (hp : 1 < p) (hr : 1 < γ) (H : ExactTable G p γ) : Low G := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt 64 hr
  refine ⟨d+1, ?_⟩
  intro n u v hu hv
  obtain ⟨E⟩ := H n 1 (fun x y => u x * v y) (fun _ => u) (fun _ => v)
    (fun _ x => by rcases hu x with h|h <;> simp [h])
    (fun _ y => by rcases hv y with h|h <;> simp [h]) (by simp)
  obtain ⟨q,hq,ha⟩ := truncate_expansion E hr d
  refine ⟨q,hq.degree,fun z => (ha z).trans ?_⟩
  simp only [Nat.cast_one, Real.one_rpow, one_mul]
  have ht : 64 ≤ γ^(d+1) := hd.le.trans (pow_le_pow_right₀ hr.le (Nat.le_succ _))
  refine div_le_div₀ (by norm_num) (norm_le hp _ zero_le_one ?_) (by norm_num) ht
  intro x y
  rcases hu x with h|h <;> rcases hv y with k|k <;> norm_num [h,k]

omit [Nonempty X] [Nonempty Y] in
theorem low_of_conicalTable (_hC : 0 < C) (hc : 0 < c) (H : ConicalTable G C c) :
    Low G := by
  have hr : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (64*C) hr
  let d := m + 1
  have hd : 1 ≤ d := Nat.succ_pos _
  have hsmall : C * Real.exp (-c * (d : ℝ)) ≤ 1/64 := by
    rw [neg_mul, Real.exp_neg, mul_comm c, Real.exp_natCast_mul, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    have hlt : 64*C < Real.exp c ^ d := hm.trans_le (pow_le_pow_right₀ hr.le (Nat.le_succ _))
    linarith
  refine ⟨d+1, ?_⟩
  intro n u v hu hv
  obtain ⟨q,hq,ha⟩ := H n 1 d hd (fun x y => u x * v y) (fun _ => u) (fun _ => v)
    (fun _ x => by rcases hu x with h|h <;> simp [h])
    (fun _ y => by rcases hv y with h|h <;> simp [h]) (by simp) 1 zero_le_one
    (fun x y => by rcases hu x with h|h <;> rcases hv y with k|k <;> norm_num [h,k])
  simp only [Nat.cast_one, mul_one] at ha
  exact ⟨q,hq.degree,fun z => (abs_le_fourier _ z).trans (ha.trans hsmall)⟩

end Arbitrary
