import Lifting.Strengthening.FixedGap
import Lifting.Strengthening.FixedFormulation

/-!
Exponential lower bounds for fixed scopes. The rank and dual-certificate
bounds require only the BCK gap. The final affine formulation statement
uses the formulation factorization interface as well.
-/
noncomputable section
namespace Arbitrary.Fixed
open Finset
open Balanced (Word)
variable {n k d : ℕ} {P : Word k → Bool} {c s ε : ℝ}

lemma choose_address (k : ℕ) (hε : 0 < ε) :
    ∃ m : ℕ, (k:ℝ) * flipMass m ≤ ε/2 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2*k / ε)
  have hm' := (div_lt_iff₀ hε).mp hm
  have hh : (m:ℝ) ≤ (m+2:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  refine ⟨m,?_⟩
  unfold flipMass
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hh hε.le]

/-- Absorb both the fixed prefactor and the extra coordinate into the exponent. -/
private lemma grow {a γ w : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hw : 0 < w) (k : ℕ) :
    ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, γ*n ≤ (d:ℝ) →
      k ≤ d ∧ Real.exp (β*n) + 1 ≤ w * Real.exp (a*d) := by
  let β := a * γ / 2
  have hβ : 0 < β := by unfold β; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (max ((k:ℝ)/γ) ((2/w)/β))
  refine ⟨β,hβ,N,?_⟩
  intro n hn d hd
  have hn' := hN.trans_le (Nat.cast_le.mpr hn)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn'
  have hk : (k:ℝ) ≤ d := by linarith [(div_lt_iff₀ hγ).mp h₁]
  refine ⟨by exact_mod_cast hk,?_⟩
  have h₃ : 2/w ≤ Real.exp (β*n) := by
    linarith [(div_lt_iff₀ hβ).mp h₂, Real.add_one_le_exp (β*n)]
  have h₄ : 1 ≤ Real.exp (β*n) := Real.one_le_exp (by positivity)
  calc
    _ ≤ 2 * Real.exp (β*n) := by linarith
    _ ≤ (Real.exp (β*n) * w) * Real.exp (β*n) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hw).mp h₃) (Real.exp_pos _).le
    _ = w * Real.exp (β*n + β*n) := by rw [Real.exp_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hw.le
      apply Real.exp_le_exp.mpr
      unfold β
      linarith [mul_le_mul_of_nonneg_left hd ha.le]

/-- All n beyond one threshold admit a single set of scopes for both bounds.
No formulation duality or certificate extraction is used in this statement. -/
theorem exponential_ranks (gap : BCK) (hP : SupportsPairwiseUniform P)
    (hs : density P < s) (hsc : s < c) (hc : c < 1) :
    ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ D : Scopes n k,
      (∀ z, D.value P z ≤ s) ∧
      ∀ r : ℕ, NNFactor (r+1) (fun x b => c - D.table P x b) ∨
        PSDFactor (r+1) (fun x b => c - D.table P x b) → Real.exp (β*n) < r := by
  obtain ⟨γ,hγ,N,hN⟩ := gap P hP hs (hsc.trans hc)
  let ε := (1-c)/2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨m,hm⟩ := choose_address k hε
  obtain ⟨C,a,hC,ha,htrans⟩ := fixed_transfer m
  obtain ⟨β,hβ,N',hN'⟩ := grow ha hγ (show 0 < ε/(2*C) by positivity) k
  refine ⟨β,hβ,max N N',?_⟩
  intro n hn
  obtain ⟨D,d,hD,hd,⟨E⟩⟩ := hN n ((le_max_left _ _).trans hn)
  obtain ⟨hkd,hsize⟩ := hN' n ((le_max_right _ _).trans hn) d hd
  have hgap := E.gap (D.instance_value P) hkd (show c + ε < 1 by unfold ε; linarith)
  refine ⟨D,hD,?_⟩
  intro r hr
  rw [D.table_slack] at hr
  have ht := htrans (r := r+1) (D.instance_value P) (fun z => (hD z).trans hsc.le)
    hc.le hkd hε hm
  have hbig := hsize.trans_lt (hr.elim (ht.1 hgap.1) (ht.2 hgap.2))
  rw [Nat.cast_add, Nat.cast_one] at hbig
  exact lt_of_add_lt_add_right hbig

theorem exponential_certificates (gap : BCK) (hP : SupportsPairwiseUniform P)
    (hs : density P < s) (hsc : s < c) (hc : c < 1) :
    ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ D : Scopes n k,
      (∀ z, D.value P z ≤ s) ∧
      ∀ r : ℕ, LPCert r (fun x b => c - D.table P x b) ∨
        SDPCert r (fun x b => c - D.table P x b) → Real.exp (β*n) < r := by
  obtain ⟨β,hβ,N,hN⟩ := exponential_ranks gap hP hs hsc hc
  refine ⟨β,hβ,N,?_⟩
  intro n hn
  obtain ⟨D,hD,hsize⟩ := hN n hn
  exact ⟨D,hD,fun r hr => hsize r (hr.imp LPCert.factor SDPCert.factor)⟩


/-- Corollary for literal sign substitutions of a single Max-P instance. -/
theorem exponential_formulations (bpz : FormulationFactorization)
    (gap : BCK) (hP : SupportsPairwiseUniform P)
    (hs : density P < s) (hsc : s < c) (hc : c < 1) :
    ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ D : Scopes n k,
      (∀ z, D.value P z ≤ s) ∧
      ∀ r : ℕ, CommonLP r (D.table P) c ∨ CommonSDP r (D.table P) c →
        Real.exp (β*n) < r := by
  obtain ⟨β,hβ,N,hN⟩ := exponential_certificates gap hP hs hsc hc
  refine ⟨β,hβ,N,?_⟩
  intro n hn
  obtain ⟨D,hD,hsize⟩ := hN n hn
  refine ⟨D,hD,?_⟩
  intro r hr
  obtain ⟨hlp,hsdp⟩ := bpz (F := D.table P) (r := r) (c := c)
  exact hsize r (hr.imp hlp hsdp)

lemma Formulates.mono {E : Type} [AddCommGroup E] [Module ℝ E]
    {K : E → Prop} {F : Word n → Word n → ℝ}
    (h : Formulates E K F s) (hsc : s ≤ c) : Formulates E K F c := by
  obtain ⟨p,e,A,eqn,pt,L,hpt,hL,hbound⟩ := h
  exact ⟨p,e,A,eqn,pt,L,hpt,hL,fun y hy hy' b => (hbound y hy hy' b).trans hsc⟩

def FactorLower (P : Word k → Bool) (α : ℝ) : Prop :=
  ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ (D : Scopes n k) (t : ℝ),
    (∀ b, IsGreatest (Set.range ((D.relabel b).value P)) t) ∧
    ∀ r : ℕ, CommonLP r (D.table P) (α*t) ∨ CommonSDP r (D.table P) (α*t) →
      Real.exp (β*n) < r


theorem factor_lower (bpz : FormulationFactorization) (gap : BCK)
    (hP : SupportsPairwiseUniform P) {α : ℝ} (ha : 1 ≤ α)
    (hρ : α * density P < 1) : FactorLower P α := by
  have hp : 0 < α := by linarith
  obtain ⟨s,hs,hsa⟩ := exists_between ((lt_div_iff₀' hp).mpr hρ)
  obtain ⟨c,hac,hc⟩ := exists_between ((lt_div_iff₀' hp).mp hsa)
  have hsn : 0 ≤ s := (show 0 ≤ density P from
    expect_nonneg fun _ _ => by split <;> norm_num).trans hs.le
  have hsc : s < c := lt_of_le_of_lt (le_mul_of_one_le_left hsn ha) hac
  obtain ⟨β,hβ,N,hN⟩ := exponential_formulations bpz gap hP hs hsc hc
  refine ⟨β,hβ,N,?_⟩
  intro n hn
  obtain ⟨D,hD,hsize⟩ := hN n hn
  obtain ⟨x,_,hx⟩ := exists_max_image univ (D.value P) univ_nonempty
  have hbound : α * D.value P x ≤ c :=
    (mul_le_mul_of_nonneg_left (hD x) hp.le).trans hac.le
  refine ⟨D,D.value P x,?_,?_⟩
  · intro b
    rw [D.range_relabel]
    refine ⟨⟨x,rfl⟩,?_⟩
    rintro _ ⟨y,rfl⟩
    exact hx y (mem_univ _)
  · intro r hr
    exact hsize r (hr.imp (fun h => Formulates.mono h hbound)
      (fun h => Formulates.mono h hbound))

end Arbitrary.Fixed
