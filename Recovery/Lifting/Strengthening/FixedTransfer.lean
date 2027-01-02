import Lifting.Strengthening.FixedCorrection

/-!
Fixed-scope transfer for the actual XOR slack matrix, with common constants
for nonnegative rank and PSD rank. In this file the address count is m+2.
-/
noncomputable section
namespace Arbitrary.Fixed
open Finset
open scoped BigOperators MatrixOrder
open Balanced (Word fourier)
open Balanced.Swap (shift DegreeLT Mat SOS)
open Balanced.Positive (Conical)
variable {n r k d m : ℕ} {I : Word n → ℝ} {c ε C a : ℝ}

def slack (c : ℝ) (I : Word n → ℝ) (x b : Word n) : ℝ := c - I (shift x b)

def NNFactor (r : ℕ) (M : Word n → Word n → ℝ) : Prop :=
  ∃ u v : Fin r → Word n → ℝ, (∀ i x, 0 ≤ u i x) ∧ (∀ i y, 0 ≤ v i y) ∧
    ∀ x y, M x y = ∑ i, u i x * v i y

def PSDFactor (r : ℕ) (M : Word n → Word n → ℝ) : Prop :=
  ∃ A B : Word n → Mat (Fin r), (∀ x, (A x).PosSemidef) ∧ (∀ y, (B y).PosSemidef) ∧
    ∀ x y, M x y = (A x * B y).trace

private lemma pay_small {C' a' : ℝ} (hC : 0 < C) (_hC' : 0 < C') (h₁ : C' ≤ C)
    (h₂ : a ≤ a') (hr : (r:ℝ) ≤ ε / (2 * C) * Real.exp (a * d)) :
    C' * Real.exp (-a' * d) * ((r:ℝ) * 1) ≤ ε/2 := by
  rw [mul_one]
  calc
    _ ≤ C * Real.exp (-a * d) * (r:ℝ) := by
      gcongr
    _ ≤ C * Real.exp (-a * d) * (ε / (2*C) * Real.exp (a*d)) := by gcongr
    _ = _ := by
      rw [neg_mul, Real.exp_neg]
      field_simp

private lemma nn_transfer (h : ConicalTable (rare m) C a) (hd : 1 ≤ d)
    (hkd : k ≤ d) (hI : Instance k I) (hc : c ≤ 1)
    (hb : (k:ℝ) * flipMass m ≤ ε/2)
    (herr : C * Real.exp (-a * d) * ((r:ℝ) * 1) ≤ ε/2)
    (hr : NNFactor r (slack c I)) : Conical d (fun z => c + ε - I z) := by
  obtain ⟨u,v,hu,hv,he⟩ := hr
  obtain ⟨q,hq,herr'⟩ := h n r d hd (repeatXor m (fun z => c - I z))
    (fun i x => u i (bits x)) (fun i y => v i (bits y)) (fun i x => hu i _)
    (fun i y => hv i _) (fun x y => he _ _) 1 zero_le_one
    (fun x y => (sub_le_self c (hI.nonneg _)).trans hc)
  rw [profile_repeat, noise_slack] at herr'
  obtain ⟨hnoise,hcorr⟩ := hI.noise_correction hkd hb
  have hpay := pay_conical (degree_slack hnoise c) hq (herr'.trans herr)
  convert hpay.add hcorr using 1
  funext z
  ring

private lemma psd_transfer (h : SOSTable (rare m) C a) (hd : 1 ≤ d)
    (hkd : k ≤ d) (hI : Instance k I) (hc : c ≤ 1)
    (hb : (k:ℝ) * flipMass m ≤ ε/2)
    (herr : C * Real.exp (-a * d) * ((r:ℝ) * 1) ≤ ε/2)
    (hr : PSDFactor r (slack c I)) : SOS (d+1) (fun z => c + ε - I z) := by
  obtain ⟨A,B,hA,hB,he⟩ := hr
  have eq (x y : Fin n → Letter m) :
      (A (bits x) * B (bits y)).trace = repeatXor m (fun z => c - I z) x y := (he _ _).symm
  obtain ⟨q,hq,herr'⟩ := h (n := n) hd (fun x => A (bits x)) (fun y => B (bits y))
    (L := 1) (fun x => hA _) (fun y => hB _) (fun x y => by
      rw [eq]
      exact (sub_le_self c (hI.nonneg _)).trans hc) zero_le_one
  simp only [eq, profile_repeat, noise_slack] at herr'
  obtain ⟨hnoise,hcorr⟩ := hI.noise_correction hkd hb
  have hpay := pay_sos (degree_slack hnoise c) hq (herr'.trans herr)
  convert hpay.add (conical_sos hcorr) using 1
  funext z
  ring

private lemma width_zero (hI : Instance k I) (hk : k = 0)
    (hopt : ∀ z, I z ≤ c) (hε : 0 < ε) : Conical d (fun z => c + ε - I z) := by
  refine .localTerm ∅ (by simp) _ (fun z => by linarith [hopt z]) ?_
  intro x y _
  obtain ⟨l,F,hF,rfl⟩ := hI
  congr 1
  refine expect_congr rfl fun t _ => ?_
  obtain ⟨_,S,hS,he⟩ := hF t
  have hs : S = ∅ := card_eq_zero.mp (by omega)
  exact he x y (by simp [hs])

/-- A single choice of constants works for all arities, instances, and shifts.
The two conclusions quantify over every factorization length, including zero. -/
theorem fixed_transfer (m : ℕ) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
    ∀ {n k d r : ℕ} {c ε : ℝ} {I : Word n → ℝ},
    Instance k I → (∀ z, I z ≤ c) → c ≤ 1 → k ≤ d → 0 < ε →
    (k:ℝ) * flipMass m ≤ ε/2 →
    ((¬ Conical d (fun z => c + ε - I z)) → NNFactor r (slack c I) →
      ε / (2*C) * Real.exp (a*d) < (r:ℝ)) ∧
    ((¬ SOS (d+1) (fun z => c + ε - I z)) → PSDFactor r (slack c I) →
      ε / (2*C) * Real.exp (a*d) < (r:ℝ)) := by
  obtain ⟨C,a,hC,ha,h⟩ := (conical_table_iff _).mpr (rare_graph m)
  obtain ⟨D,b,hD,hb,g⟩ := (sos_table_iff _).mpr (rare_graph m)
  have hmax : 0 < max C D := lt_max_of_lt_left hC
  refine ⟨max C D, min a b, hmax, lt_min ha hb, ?_⟩
  intro n k d r c ε I hI hopt hc hkd hε hflip
  by_cases hd : 1 ≤ d
  · constructor
    · intro hbad hr
      exact lt_of_not_ge fun hsmall => hbad (nn_transfer h hd hkd hI hc hflip
        (pay_small hmax hC (le_max_left _ _) (min_le_left _ _) hsmall) hr)
    · intro hbad hr
      exact lt_of_not_ge fun hsmall => hbad (psd_transfer g hd hkd hI hc hflip
        (pay_small hmax hD (le_max_right _ _) (min_le_right _ _) hsmall) hr)
  · have hz := width_zero (d := d) hI (by omega) hopt hε
    exact ⟨fun hbad => (hbad hz).elim, fun hbad => (hbad (conical_sos hz)).elim⟩

end Arbitrary.Fixed
