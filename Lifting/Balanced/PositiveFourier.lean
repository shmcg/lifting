import Lifting.Balanced.PositiveConical

/-! Positive recovery with an exponentially small Fourier ℓ₁ error. -/
noncomputable section
namespace Balanced
open Finset
open scoped BigOperators
variable {n : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

namespace Positive

lemma orth (s t : Mask n) :
    fourier (chi s) t = if s = t then 1 else 0 := by
  let h (S : Mask n) (i : Fin n) (b : Bool) := if i ∈ S then sgn b else 1
  have he (S : Mask n) (z : Word n) : chi S z = ∏ i, h S i (z i) := by
    simp [h,chi,prod_ite_mem]
  simp only [fourier, he, ← prod_mul_distrib]
  rw [Signed.tensorMean (fun i a => h s i a * h t i a)]
  by_cases hh : s = t
  · rw [ite_eq_left hh, hh]
    apply prod_eq_one
    intro i _
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
    by_cases hi : i ∈ t <;> norm_num [h,hi,sgn]
  rw [ite_eq_right hh]
  have : ∃ i, ¬(i ∈ s ↔ i ∈ t) := by
    by_contra! h'
    exact hh (Finset.ext h')
  obtain ⟨i,hi⟩ := this
  apply prod_eq_zero (mem_univ i)
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs,ht] at hi <;> norm_num [h,hs,ht,sgn]

lemma cut_coeff (f : Word n → ℝ) (d : ℕ) (s : Mask n) :
    fourier (cutFourier d f) s = if s.card ≤ d then fourier f s else 0 := by
  simp only [fourier,cutFourier,sum_mul,expect_sum_comm]
  rw [sum_eq_single_of_mem s (mem_univ _)]
  · by_cases hs : s.card ≤ d
    · simp only [hs, ↓reduceIte,mul_assoc, ← mul_expect]
      change fourier f s * fourier (chi s) s = fourier f s
      simp [orth]
    simp [hs]
  · intro t _ ht
    by_cases h : t.card ≤ d
    · simp only [h, ↓reduceIte,mul_assoc, ← mul_expect]
      change fourier f t * fourier (chi t) s = 0
      simp [orth,ht]
    simp [h]

lemma error_bound {f : Word n → ℝ} {r γ l C : ℝ} (d : ℕ) (hr : 1 < r) (hγ : r < γ)
    (hl : r ≤ l) (h : weightedMass l f ≤ C) (hC : 0 ≤ C) :
    (∑ s, |fourier (fun z => f z - (cutFourier d f z + eta γ r d * C)) s|) ≤
      (1 + 1/(γ-r))/r^d * C := by
  let q := eta γ r d * C
  have hq : 0 ≤ q := mul_nonneg (eta_nn hr hγ d) hC
  have hr' : 0 < r := by linarith
  have ha (s : Mask n) :
      |fourier (fun z => f z - (cutFourier d f z + q)) s| ≤
        l^s.card * |fourier f s| / r^d + (if s = ∅ then q else 0) := by
    have aux :
        fourier (fun z => f z - (cutFourier d f z + q)) s =
          fourier f s - (fourier (cutFourier d f) s + q * fourier (chi ∅) s) := by
      simp only [fourier, chi, prod_empty, one_mul, sub_mul,add_mul,
        expect_sub_distrib,expect_add_distrib, ← mul_expect]
    rw [aux,cut_coeff,orth]
    have hn : 0 ≤ l^s.card * |fourier f s| / r^d := by
      have : 0 < l := hr'.trans_le hl
      positivity
    by_cases hs : s = ∅
    · simp [hs, abs_of_nonneg hq]
      positivity
    rw [ite_eq_right (Ne.symm hs),ite_eq_right hs,mul_zero,add_zero,add_zero]
    split
    · simpa using hn
    · rename_i hd
      rw [sub_zero,le_div_iff₀ (by positivity : 0 < r^d),mul_comm]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact (pow_le_pow_right₀ hr.le (by omega : d ≤ s.card)).trans (pow_le_pow_left₀ hr'.le hl _)
  refine le_trans (sum_le_sum fun s _ => ha s) ?_
  rw [sum_add_distrib, ← sum_div]
  simp only [sum_ite_eq',mem_univ,↓reduceIte]
  refine le_trans (add_le_add_left (div_le_div_of_nonneg_right h (by positivity : 0 ≤ r^d)) q) ?_
  unfold q eta
  exact le_of_eq (by ring)

end Positive

open Balanced.Positive

def ConicalRecovery (G : Gadget X Y) (r p B : ℝ) : Prop :=
  ∀ (n d : ℕ) {ι : Type} [Fintype ι] (M : (Fin n → X) → (Fin n → Y) → ℝ)
    (u : ι → (Fin n → X) → ℝ) (v : ι → (Fin n → Y) → ℝ),
    (∀ i x, 0 ≤ u i x) → (∀ i y, 0 ≤ v i y) →
    (∀ x y, M x y = ∑ i, u i x * v i y) →
    ∃ q, Conical d q ∧ (∑ s, |fourier (fun z => profile G M z - q z) s|) ≤
      B/r^d * (∑ i, normp p (u i) * normp p (v i))

namespace Positive

lemma ClipData.approx {ρ : Bool → X → Y → ℝ} {γ l p r : ℝ} (H : ClipData ρ γ l p)
    (hr : 1 < r) (hγ : r < γ) (hl : r ≤ l)
    (n d : ℕ) {ι : Type} [Fintype ι] (M : (Fin n → X) → (Fin n → Y) → ℝ)
    (u : ι → (Fin n → X) → ℝ) (v : ι → (Fin n → Y) → ℝ)
    (hu : ∀ i x, 0 ≤ u i x) (hv : ∀ i y, 0 ≤ v i y) (h : ∀ x y, M x y = ∑ i, u i x * v i y) :
    ∃ q, Conical d q ∧ (∑ s, |fourier (fun z => densityProfile ρ M z - q z) s|) ≤
      (1+1/(γ-r))/r^d * (∑ i, normp p (u i) * normp p (v i)) := by
  let f (i : ι) := densityProfile ρ (fun x y => u i x * v i y)
  let C (i : ι) := normp p (u i) * normp p (v i)
  let q (i : ι) (z : Word n) := cutFourier d (f i) z + eta γ r d * C i
  have he (z : Word n) : densityProfile ρ M z = ∑ i, f i z := by
    simp only [f, densityProfile, h, sum_mul, expect_sum_comm]
  refine ⟨(fun z => ∑ i, q i z), Conical.sum _ q
    (fun i => H.clip hr hγ hl (u i) (v i) (hu i) (hv i) d), ?_⟩
  have hq (i : ι) :
      (∑ s, |fourier (fun z => f i z - q i z) s|) ≤ (1 + 1/(γ-r))/r^d * C i :=
    error_bound d hr hγ hl (H.budget (u i) (v i) (hu i) (hv i))
      (mul_nonneg (np_nn _ _) (np_nn _ _))
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum (fun i _ => hq i))
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  simp only [fourier, he, ← sum_sub_distrib, sum_mul, expect_sum_comm]
  exact abs_sum_le_sum_abs _ _

/-- A smaller width penalty preserves the same subcubes and coefficients. -/
def Expansion.lower_base {r γ C : ℝ} {f : Word n → ℝ} (E : Expansion γ C f)
    (hr : 0 ≤ r) (hγ : r ≤ γ) : Expansion r C f := by
  let := E.fin
  refine ⟨E.I,E.fin,E.s,E.c,E.nn,E.eq,?_⟩
  intro z
  refine le_trans (sum_le_sum fun i _ => ?_) (E.price z)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hγ _)
    (mul_nonneg (E.nn _) (cube_nn _ _))

variable [Nonempty X] [Nonempty Y]

lemma approx_all {G : Gadget X Y} {p γ r l : ℝ}
    (hr : 1 < r) (hγ : r < γ) (hl : r ≤ l)
    (S : Step G γ p) (L : FourierBudget G l p) :
    ConicalRecovery G r p (1 + 1/(γ-r)) :=
  (clip_data S L).approx hr hγ hl

end Positive

/-- The exact expansion and the Fourier approximation can be obtained at one
common p and one common base r > 1, for every word length and cutoff. -/
theorem exists_positive_fourier_iff_rank [Nonempty X] [Nonempty Y] (G : Gadget X Y) :
    (∃ p r B : ℝ, 1 < p ∧ p < 2 ∧ 1 < r ∧ 0 < B ∧
      PositiveRecovery G r p ∧ ConicalRecovery G r p B) ↔ 2 ≤ (Matrix.of G.g).rank := by
  constructor
  · rintro ⟨p,r,_,hp,hp',hr,_,H,_⟩
    exact (exists_positive_iff_rank G).mp ⟨p,r,hp,hp',hr,H⟩
  intro hrank
  obtain ⟨p,γ,l,hp,hp',hg,hl,S,L⟩ := calibrated G ((not_factorable_iff_rank G).mpr hrank)
  let r := (1 + min γ l)/2
  have hr : 1 < r := by unfold r; linarith [lt_min hg hl]
  have hγ : r < γ := by unfold r; linarith [min_le_left γ l]
  have hl' : r ≤ l := by unfold r; linarith [min_le_right γ l]
  have : 0 < γ-r := by linarith
  refine ⟨p,r,1+1/(γ-r),hp,hp',hr,by positivity,?_,approx_all hr hγ hl' S L⟩
  intro n ι _ M u v hu hv h
  obtain ⟨E⟩ := factorization hp hg S M u v hu hv h
  exact ⟨E.lower_base (by linarith) hγ.le⟩

end Balanced
