import Lifting.Strengthening.FixedCorollary
import Lifting.Strengthening.FixedFactor

/-!
The fixed-scope lower bounds. The finite-instance theorem takes an explicit
pseudoexpectation and invokes no CSP gap theorem. For the asymptotic statement
the only imported mathematical hypothesis is the Barak–Chan–Kothari gap.
-/
noncomputable section
namespace Arbitrary.Fixed
open Balanced (Word)

/-- A uniform exponential bound for a single hard instance, with the exponent
measured in its pseudoexpectation root degree. The constant term in a dual
certificate costs one extra coordinate. -/
theorem fixed_scope_instance (k : ℕ) {c : ℝ} (hc : c < 1) :
    ∃ B a : ℝ, 0 < B ∧ 0 < a ∧
      ∀ {n d r : ℕ} {P : Word k → Bool} {D : Scopes n k},
        k ≤ d → (∀ z, D.value P z ≤ c) → PseudoExpectation (D.value P) d →
        (CommonLP r (D.table P) c → B * Real.exp (a*d) < (r:ℝ)+1) ∧
        (CommonSDP r (D.table P) c → B * Real.exp (a*d) < (r:ℝ)+1) := by
  let ε := (1-c)/2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨m,hm⟩ := choose_address k hε
  obtain ⟨C,a,hC,ha,htrans⟩ := fixed_transfer m
  refine ⟨ε/(2*C),a,by positivity,ha,?_⟩
  intro n d r P D hkd hopt E
  have hgap := E.gap (D.instance_value P) hkd (show c + ε < 1 by unfold ε; linarith)
  have ht := htrans (r := r+1) (D.instance_value P) hopt hc.le hkd hε hm
  have hf := factorization.ranks (F := D.table P) (r := r) (c := c)
  rw [D.table_slack] at hf
  rw [Nat.cast_add, Nat.cast_one] at ht
  exact ⟨fun h => ht.1 hgap.1 (hf.1 h), fun h => ht.2 hgap.2 (hf.2 h)⟩

/-- Corollary 8.4. The quantified formulations share the whole feasible
region and the assignment points across all variable-wise sign changes.
Scopes and objective ranges are preserved by Scopes.unchanged and
Scopes.range_relabel. -/
theorem fixed_scope_lower_bounds (gap : BCK) {k : ℕ} {P : Word k → Bool}
    (hP : SupportsPairwiseUniform P) {s c : ℝ}
    (hs : density P < s) (hsc : s < c) (hc : c < 1) :
    ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ D : Scopes n k,
      (∀ z, D.value P z ≤ s) ∧
      ∀ r : ℕ, CommonLP r (D.table P) c ∨ CommonSDP r (D.table P) c →
        Real.exp (β*n) < r :=
  exponential_formulations factorization gap hP hs hsc hc

theorem fixed_scope_factor (gap : BCK) {k : ℕ} {P : Word k → Bool}
    (hP : SupportsPairwiseUniform P) {α : ℝ} (ha : 1 ≤ α)
    (hρ : α * density P < 1) : FactorLower P α :=
  factor_lower factorization gap hP ha hρ


/-- Common assignment points and a single feasible cone for all Max-P
instances, with the guarantee requested only for optimum at most s. -/
def Relaxation (n : ℕ) {k : ℕ} (P : Word k → Bool) (c s : ℝ)
    (E : Type) [AddCommGroup E] [Module ℝ E] (K : E → Prop) : Prop :=
  ∃ (p e : ℕ) (A : (Fin p → ℝ) →ᵃ[ℝ] E)
      (eqn : (Fin p → ℝ) →ᵃ[ℝ] (Fin e → ℝ))
      (pt : Word n → (Fin p → ℝ)) (L : Scopes n k → ((Fin p → ℝ) →ᵃ[ℝ] ℝ)),
      (∀ x, eqn (pt x) = 0 ∧ K (A (pt x))) ∧
      (∀ x D, L D (pt x) = D.value P x) ∧
      ∀ D, (∀ z, D.value P z ≤ s) → ∀ y, eqn y = 0 → K (A y) → L D y ≤ c

lemma Relaxation.restrict {n k : ℕ} {P : Word k → Bool} {c s : ℝ}
    {E : Type} [AddCommGroup E] [Module ℝ E] {K : E → Prop} {D : Scopes n k}
    (h : Relaxation n P c s E K) (hD : ∀ z, D.value P z ≤ s) :
    Formulates E K (D.table P) c := by
  obtain ⟨p,e,A,eqn,pt,L,hpt,hL,hcert⟩ := h
  refine ⟨p,e,A,eqn,pt,fun b => L (D.relabel b),hpt,fun x b => hL _ _,?_⟩
  intro y hy hy' b
  exact hcert _ (fun z => (D.relabel_value P b z).trans_le (hD _)) y hy hy'

/-- In particular, the same lower bound holds for every (c,s) relaxation. -/
theorem all_instances_lower_bounds (gap : BCK) {k : ℕ} {P : Word k → Bool}
    (hP : SupportsPairwiseUniform P) {s c : ℝ}
    (hs : density P < s) (hsc : s < c) (hc : c < 1) :
    ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ r : ℕ,
      Relaxation n P c s (Fin r → ℝ) (fun v => ∀ i, 0 ≤ v i) ∨
      Relaxation n P c s (Balanced.Swap.Mat (Fin r)) Matrix.PosSemidef →
      Real.exp (β*n) < r := by
  obtain ⟨β,hβ,N,hN⟩ := fixed_scope_lower_bounds gap hP hs hsc hc
  refine ⟨β,hβ,N,?_⟩
  intro n hn r h
  obtain ⟨D,hD,hsize⟩ := hN n hn
  exact hsize r (h.imp (fun h => h.restrict hD) (fun h => h.restrict hD))

end Arbitrary.Fixed
