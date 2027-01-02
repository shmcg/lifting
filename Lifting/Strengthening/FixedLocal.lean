import Lifting.Strengthening.FixedGadget
import Lifting.Arbitrary.Characterization

/-!
The loss from masking the variables in one constraint is at most the sum
of the flip probabilities on its scope. The correction is local on that
same scope, even when different constraints share variables.
-/
noncomputable section
namespace Arbitrary.Fixed
open Finset
open scoped BigOperators
open Balanced (Word)
open Balanced.Swap (shift DegreeLT SOS)
open Balanced.Positive (Conical)

variable {n k d m : ℕ} {J I : Word n → ℝ} {b : ℝ}

def Constraint (k : ℕ) (J : Word n → ℝ) : Prop :=
  (∀ x, 0 ≤ J x ∧ J x ≤ 1) ∧
  ∃ S : Finset (Fin n), S.card ≤ k ∧
    ∀ x y, (∀ i ∈ S, x i = y i) → J x = J y

/-- The index enumerates occurrences, so repeated constraints are allowed. -/
def Instance (k : ℕ) (I : Word n → ℝ) : Prop :=
  ∃ (l : ℕ) (F : Fin (l+1) → Word n → ℝ), (∀ t, Constraint k (F t)) ∧
    I = fun z => 𝔼 t, F t z

theorem Instance.nonneg (h : Instance k I) (z : Word n) : 0 ≤ I z := by
  obtain ⟨l,F,hF,rfl⟩ := h
  exact expect_nonneg fun t _ => ((hF t).1 z).1

theorem conical_sos (h : Conical d I) : SOS (d+1) I := by
  induction h with
  | add _ _ ih ig => exact .add ih ig
  | localTerm S hS f hf he =>
    have hroot : DegreeLT (d+1) (fun z => Real.sqrt (f z)) :=
      .depends S (by omega) _ (fun x y hxy => congrArg Real.sqrt (he x y hxy))
    simpa only [Real.sq_sqrt (hf _)] using SOS.square hroot

private lemma noisy_constraint (h : Constraint k J) (hkd : k ≤ d)
    (hb : (k:ℝ) * flipMass m ≤ b) :
    Conical d (noise m J) ∧ Conical d (fun z => noise m J z - J z + b) := by
  obtain ⟨hj,S,hS,hdep⟩ := h
  have hn (x y : Word n) (e : ∀ k ∈ S, x k = y k) : noise m J x = noise m J y := by
    apply expect_congr rfl
    intro i _
    apply expect_congr rfl
    intro j _
    exact hdep _ _ fun k hk => by simp only [shift, e k hk]
  refine ⟨.localTerm S (hS.trans hkd) _ (fun _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => (hj _).1) hn,
    .localTerm S (hS.trans hkd) _ ?_ (fun x y e => by rw [hn x y e, hdep x y e])⟩
  intro z
  have point (i j : Addresses m n) :
      J z ≤ J (shift z (mask i j)) + ∑ l ∈ S, if mask i j l then (1:ℝ) else 0 := by
    by_cases h : ∀ l ∈ S, mask i j l = false
    · have e : J z = J (shift z (mask i j)) :=
        hdep _ _ fun l hl => by simp [shift, h l hl]
      rw [e]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by split <;> norm_num)
    · push Not at h
      obtain ⟨l,hl,hf⟩ := h
      have hs : (1:ℝ) ≤ ∑ u ∈ S, if mask i j u then (1:ℝ) else 0 := by
        apply le_trans (b := if mask i j l then (1:ℝ) else 0) (by simp [hf])
        exact single_le_sum (f := fun u => if mask i j u then (1:ℝ) else 0)
          (fun _ _ => by split <;> norm_num) hl
      exact (hj z).2.trans (hs.trans (le_add_of_nonneg_left (hj _).1))
  have hh := expect_le_expect (s := univ) fun i _ =>
    expect_le_expect (s := univ) fun j _ => point i j
  simp only [Fintype.expect_const, expect_add_distrib, expect_sum_comm,
    hit_probability, sum_const, nsmul_eq_mul] at hh
  have hh' : (S.card : ℝ) * flipMass m ≤ b :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hS)
      (show 0 ≤ flipMass m by unfold flipMass; positivity)).trans hb
  unfold noise
  linarith

private lemma conical_mean {l : ℕ} {F : Fin (l+1) → Word n → ℝ} (h : ∀ t, Conical d (F t)) :
    Conical d (fun z => 𝔼 t, F t z) := by
  simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  exact .scale (by positivity) (.sum univ F h)

theorem Instance.noise_correction (h : Instance k I) (hkd : k ≤ d)
    (hb : (k:ℝ) * flipMass m ≤ b) :
    Conical d (noise m I) ∧ Conical d (fun z => noise m I z - I z + b) := by
  obtain ⟨l,F,hF,rfl⟩ := h
  have he (z : Word n) : (𝔼 t, noise m (F t) z) = noise m (fun x => 𝔼 t, F t x) z := by
    unfold noise
    rw [expect_comm]
    exact expect_congr rfl fun _ _ => expect_comm _ _ _
  have h₁ := conical_mean (fun t => (noisy_constraint (hF t) hkd hb).1)
  have h₂ := conical_mean (fun t => (noisy_constraint (hF t) hkd hb).2)
  simp only [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, he] at h₂
  simp only [he] at h₁
  exact ⟨h₁,h₂⟩

lemma noise_slack (m : ℕ) (c : ℝ) (I : Word n → ℝ) :
    noise m (fun z => c - I z) = (fun z => c - noise m I z) := by
  funext z
  simp only [noise, expect_sub_distrib, Fintype.expect_const]

lemma degree_slack {f : Word n → ℝ} (h : Conical d f) (c : ℝ) :
    DegreeLT (d+1) (fun z => c - f z) := by
  have hc : DegreeLT (d+1) (fun _ : Word n => c) :=
    .depends ∅ (by simp) _ fun _ _ _ => rfl
  simpa only [neg_one_mul, sub_eq_add_neg] using hc.add (h.degree.smul (-1))

end Arbitrary.Fixed
