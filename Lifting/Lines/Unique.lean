/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.Communication.Protocol
import CslibFrontier.Computability.Communication.NIH.Disjointness
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith

/-!
# A one-sided test for unique disjointness

Use two independent public seeds and answer disjoint only if both tests agree on that
answer. This reduces the error on a unique intersection from at most one half to at
most one quarter, while keeping the answer exact on disjoint inputs. The number-in-hand
lower bound from CSLib-frontier then gives a bound on the depth of the original test.
-/

public section

namespace Cslib.Communication.Lifting.Lines

open Finset Cslib.Probability

private def asView {X : Type} : Protocol X X Bool → ViewProtocol (fun _ : Fin 2 => X) Bool
  | .output b => .output b
  | .alice send p q => .speak 0 send (asView p) (asView q)
  | .bob send p q => .speak 1 send (asView p) (asView q)

private theorem asView_run {X : Type} (p : Protocol X X Bool) (x : Fin 2 → X) :
    (asView p).run NIH.view x = p.run (x 0) (x 1) := by
  induction p with
  | output => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [asView, ih₀, ih₁]

private theorem asView_depth {X : Type} (p : Protocol X X Bool) :
    (asView p).depth = p.depth := by
  induction p with
  | output => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [asView, ih₀, ih₁]

variable {Ω : Type} [Fintype Ω]

private theorem two_seed_error (f : Ω → Bool) (target : Bool)
    (h0 : target = true → ∀ w, f w = true)
    (h1 : target = false → Fintype.card Ω ≤ 2 * (univ.filter fun w => f w = false).card)
    (E : Finset (Ω × Ω))
    (hE : ∀ w ∈ E, target ≠ (f w.1 && f w.2)) :
    3 * E.card ≤ Fintype.card (Ω × Ω) := by
  cases target with
  | true =>
    have h : E = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw =>
      hE w hw (by simp [h0 rfl])
    simp [h]
  | false =>
    let A := univ.filter fun w => f w = true
    have hsub : E ⊆ A ×ˢ A := by
      intro w hw
      have hf : (f w.1 && f w.2) = true := by
        cases h : (f w.1 && f w.2)
        · exact (hE w hw h.symm).elim
        · rfl
      simpa [A] using (Bool.and_eq_true _ _).mp hf
    have hcount : 2 * A.card ≤ Fintype.card Ω := by
      have h := card_filter_add_card_filter_not (s := univ) (fun w => f w = true)
      simp only [Bool.not_eq_true, card_univ] at h
      specialize h1 rfl
      unfold A
      omega
    rw [Fintype.card_prod]
    have hsq := Nat.mul_le_mul hcount hcount
    have hle := card_le_card hsub
    rw [card_product] at hle
    nlinarith

/-- A depth bound for a public-coin protocol that always answers true on disjoint inputs
and answers false for at least half the seeds when there is a unique intersection.
There is no hypothesis on inputs with two or more intersections. -/
theorem unique_bound [Nonempty Ω] {n d : ℕ}
    (p : Ω → Protocol (Fin n → Bool) (Fin n → Bool) Bool)
    (hd : ∀ w, (p w).depth ≤ d)
    (hzero : ∀ x y : Fin n → Bool, (∀ i, ¬(x i = true ∧ y i = true)) →
      ∀ w, (p w).run x y = true)
    (hone : ∀ x y : Fin n → Bool, (∃! i, x i = true ∧ y i = true) →
      Fintype.card Ω ≤ 2 * (univ.filter fun w => (p w).run x y = false).card) :
    n ≤ 288 * d := by
  classical
  let Q (w : Ω × Ω) : ViewProtocol (fun _ : Fin 2 => BitString n) Bool :=
    ViewProtocol.runAll (k := 2) (fun i => asView (p (if i = 0 then w.1 else w.2)))
      (fun b => b 0 && b 1)
  let π : ViewProtocol.PublicCoin (fun _ : Fin 2 => BitString n) Bool :=
    (PMF.uniformOfFintype (Ω × Ω)).map Q
  have hdepth : π.depth ≤ ((2 * d : ℕ) : ℕ∞) := by
    refine ViewProtocol.PublicCoin.depth_le_iff.mpr fun q hq => ?_
    obtain ⟨w, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    have h : (Q w).depth ≤ 2 * d :=
      ViewProtocol.depth_runAll_le fun i => (asView_depth _).trans_le (hd _)
    exact_mod_cast h
  have hsol : π.Solves NIH.view (1 / 3) (fun x b => NIH.disjointness 2 n x = b)
      (NIH.UniqueDisjointDomain 2 n) := by
    refine ViewProtocol.PublicCoin.solves_iff.mpr fun x hx => ?_
    let f (w : Ω) := (p w).run (x 0) (x 1)
    have h0 : NIH.disjointness 2 n x = true → ∀ w, f w = true := by
      intro ht
      refine hzero (x 0) (x 1) fun i hi => ?_
      have hdj := of_decide_eq_true ht i
      rw [Fin.exists_fin_two] at hdj
      simp [hi.1, hi.2] at hdj
    have h1 : NIH.disjointness 2 n x = false →
        Fintype.card Ω ≤ 2 * (univ.filter fun w => f w = false).card := by
      intro hf
      apply hone (x 0) (x 1)
      have hex : ∃ i, ∀ j : Fin 2, x j i = true := by
        by_contra! h
        apply Bool.false_ne_true
        rw [← hf]
        exact decide_eq_true (by simpa using h)
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, ⟨hi 0, hi 1⟩, fun k hk => hx.2 k i (Fin.forall_fin_two.mpr hk) hi⟩
    unfold π
    rw [ViewProtocol.PublicCoin.errorProb_eq, PMF.errorProb, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_uniformOfFintype_toReal]
    rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by norm_num), one_mul, mul_comm]
    norm_cast
    refine two_seed_error f (NIH.disjointness 2 n x) h0 h1 _ fun w hw => ?_
    simpa [Q, asView_run, f] using (mem_filter.mp hw).2
  have h := NIH.le_depth_of_solves_uniqueDisjoint_one_third le_rfl π hsol hdepth
  omega

end Cslib.Communication.Lifting.Lines
