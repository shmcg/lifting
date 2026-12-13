/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Probability
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A limit on black-box amplification by monotone DNFs

For a uniform trit at each coordinate, "nonzero" gives independent bits
of bias 2/3 and "equal to one" gives independent bits of bias 1/3. A
monotone DNF of width w loses at most a factor 2ʷ in acceptance probability
when moving from the first bias to the second. The width bound places
no restriction on how a verifier might exploit the original rectangles.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM

open Finset
open scoped Classical

variable {n w r : ℕ}

/-- The monotone DNF with one positive term per set in T. -/
def dnf (T : Finset (Finset (Fin n))) (U : Finset (Fin n)) : Prop :=
  ∃ S ∈ T, S ⊆ U

/-- Acceptance on a product distribution of bias 2/3. -/
def biasTwoThirds (T : Finset (Finset (Fin n))) : ℝ :=
  prob fun u : Fin n → Fin 3 => dnf T (univ.filter fun i => u i ≠ 0)

/-- Acceptance on a product distribution of bias 1/3. -/
def biasOneThird (T : Finset (Finset (Fin n))) : ℝ :=
  prob fun u : Fin n → Fin 3 => dnf T (univ.filter fun i => u i = 1)

namespace Thinning

private abbrev Tape (n : ℕ) := (Fin n → Fin 3) × (Fin n → Bool)

private def thin (u : Fin n → Fin 3) (v : Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun i => u i ≠ 0 ∧ v i = true

/-- Swap two of the six equally likely outcomes at each coordinate. -/
private def recode (n : ℕ) : Equiv.Perm (Tape n) :=
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 3) (fun _ => Bool)
  e.symm.trans ((Equiv.arrowCongr (Equiv.refl (Fin n))
    (Equiv.swap ((2:Fin 3),true) (1,false))).trans e)

private theorem recode_correct (z : Tape n) :
    thin z.1 z.2 = univ.filter fun i => (recode n z).1 i = 1 := by
  ext i
  simp only [thin, mem_filter, mem_univ, true_and]
  change z.1 i ≠ 0 ∧ z.2 i = true ↔
    (Equiv.swap ((2:Fin 3),true) (1,false) (z.1 i,z.2 i)).1 = 1
  exact (by decide : ∀ (a : Fin 3) (b : Bool),
    a ≠ 0 ∧ b = true ↔ (Equiv.swap ((2:Fin 3),true) (1,false) (a,b)).1 = 1) _ _

variable (T : Finset (Finset (Fin n)))

private theorem recode_prob :
    prob (fun z : Tape n => dnf T (thin z.1 z.2)) = biasOneThird T := by
  unfold biasOneThird
  rw [← prob_prod_left (R := Fin n → Fin 3) (T := Fin n → Bool)]
  unfold prob
  congr 1
  rw [card_filter, card_filter]
  apply congrArg Nat.cast
  apply Fintype.sum_equiv (recode n)
  intro z
  simp only [recode_correct]

/-- An accepting term survives whenever all of its coordinates are retained.
Recover the original thinning choices by keeping precisely the forced bits. -/
private theorem term_survives (hw : ∀ S ∈ T, S.card ≤ w) (u : Fin n → Fin 3)
    (hu : dnf T (univ.filter fun i => u i ≠ 0)) :
    Fintype.card (Fin n → Bool) ≤
      2^w * (univ.filter fun v : Fin n → Bool => dnf T (thin u v)).card := by
  obtain ⟨S, hS, hsub⟩ := hu
  let force (v : Fin n → Bool) (i : Fin n) := if i ∈ S then true else v i
  have hforce (v) : dnf T (thin u (force v)) := by
    refine ⟨S, hS, fun i hi => mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
    · exact (mem_filter.mp (hsub hi)).2
    · simp [force, hi]
  let enc : (Fin n → Bool) → (S → Bool) × {v : Fin n → Bool // dnf T (thin u v)} :=
    fun v => (fun i => v i, ⟨force v, hforce v⟩)
  have hinj : Function.Injective enc := by
    intro v v' he
    funext i
    by_cases hi : i ∈ S
    · exact congrFun (congrArg Prod.fst he) ⟨i, hi⟩
    · have ht : force v = force v' := congrArg (fun p => p.2.val) he
      simpa [force, hi] using congrFun ht i
  have h := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_prod, Fintype.card_fun (α := ↥S), Fintype.card_bool, Fintype.card_coe,
    Fintype.card_subtype] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (hw S hS)))

end Thinning

open Thinning

/-- Independent thinning lowers acceptance by a factor of at most 2ʷ. -/
theorem monotone_dnf_thinning (T : Finset (Finset (Fin n))) (hw : ∀ S ∈ T, S.card ≤ w) :
    biasTwoThirds T ≤ 2^w * biasOneThird T := by
  rw [← recode_prob]
  unfold biasTwoThirds
  rw [← prob_prod_left (R := Fin n → Fin 3) (T := Fin n → Bool)]
  unfold prob
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  rw [card_filter, card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun u _ => ?_
  by_cases hu : dnf T (univ.filter fun i => u i ≠ 0)
  · simpa only [hu, ite_true, sum_const, card_univ, smul_eq_mul, mul_one, card_filter] using
      term_survives T hw u hu
  · simp [hu]

/-- Achieving soundness 2⁻ʳ from independent trials with the displayed
two biases requires positive terms of width at least r. -/
theorem monotone_dnf_width (T : Finset (Finset (Fin n))) (hw : ∀ S ∈ T, S.card ≤ w)
    (hc : 2/3 ≤ biasTwoThirds T) (hs : biasOneThird T ≤ 1/2^r) : r ≤ w := by
  have hb := hc.trans ((monotone_dnf_thinning T hw).trans
    (mul_le_mul_of_nonneg_left hs (by positivity)))
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)] at hb
  by_contra! h
  have hp : (2:ℝ)^(w+1) ≤ 2^r := pow_le_pow_right₀ (by norm_num) h
  rw [pow_succ] at hp
  linarith [show (0:ℝ) < 2^w by positivity]

end Cslib.Communication.Hierarchy.AM
