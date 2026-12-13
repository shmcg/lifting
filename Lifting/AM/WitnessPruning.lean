/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.WitnessDisj

/-!
# Simultaneous bounds under pruning

One may shrink Alice's side of each rectangle on each tape, preserving
all previously accepted yes inputs. In fact, one may replace the rectangles
arbitrarily, provided the tape retains its accepted yes inputs and accepts
no additional no inputs. The same quarter of tapes works for every such
replacement. To see this, select a violating replacement wherever one exists,
then apply the original bound to the resulting protocol.
-/

@[expose] public section

namespace Cslib.Communication.Hierarchy.AM

variable {ι X Y R : Type} [Fintype R]

/-- Pointwise improvement of a tape's decisions, with the label budget fixed. -/
def Improves (f : X → Y → Prop) (A : ι → X → Prop) (B : ι → Y → Prop)
    (A' : ι → X → Prop) (B' : ι → Y → Prop) : Prop :=
  (∀ x y, f x y → (∃ i, A i x ∧ B i y) → ∃ i, A' i x ∧ B' i y) ∧
  (∀ x y, ¬ f x y → (∃ i, A' i x ∧ B' i y) → ∃ i, A i x ∧ B i y)

/-- Pruning Alice's lists while retaining every accepted yes input is allowed. -/
theorem Improves.of_pruning {f : X → Y → Prop} {A A' : ι → X → Prop}
    {B : ι → Y → Prop} (hsub : ∀ i x, A' i x → A i x)
    (hkeep : ∀ x y, f x y → (∃ i, A i x ∧ B i y) → ∃ i, A' i x ∧ B i y) :
    Improves f A B A' B := by
  refine ⟨hkeep, ?_⟩
  rintro x y _ ⟨i, hi, hj⟩
  exact ⟨i, hsub i x hi, hj⟩

private theorem prob_improvements {f : X → Y → Prop} (A : R → ι → X → Prop)
    (B : R → ι → Y → Prop)
    (hc : ∀ x y, f x y → 2/3 ≤ prob (fun r => ∃ i, A r i x ∧ B r i y))
    (hs : ∀ x y, ¬ f x y → prob (fun r => ∃ i, A r i x ∧ B r i y) ≤ 1/3)
    (P : (ι → X → Prop) → (ι → Y → Prop) → Prop)
    (h : ∀ (C : R → ι → X → Prop) (D : R → ι → Y → Prop),
      (∀ x y, f x y → 2/3 ≤ prob (fun r => ∃ i, C r i x ∧ D r i y)) →
      (∀ x y, ¬ f x y → prob (fun r => ∃ i, C r i x ∧ D r i y) ≤ 1/3) →
      1/4 ≤ prob (fun r => P (C r) (D r))) :
    1/4 ≤ prob (fun r => ∀ C D, Improves f (A r) (B r) C D → P C D) := by
  classical
  have sel (r : R) : ∃ C D, Improves f (A r) (B r) C D ∧
      (P C D → ∀ C' D', Improves f (A r) (B r) C' D' → P C' D') := by
    by_cases hr : ∀ C D, Improves f (A r) (B r) C D → P C D
    · exact ⟨A r, B r, ⟨fun _ _ _ => id, fun _ _ _ => id⟩, fun _ => hr⟩
    push Not at hr
    obtain ⟨C, D, hi, hp⟩ := hr
    exact ⟨C, D, hi, fun he => (hp he).elim⟩
  choose C D hi hp using sel
  apply le_trans (h C D ?_ ?_) (prob_mono hp)
  · exact fun x y hf => (hc x y hf).trans (prob_mono fun r => (hi r).1 x y hf)
  · exact fun x y hf => (prob_mono fun r => (hi r).2 x y hf).trans (hs x y hf)

variable [Nonempty R] {n c d : ℕ}

/-- On a common quarter of tapes, all pointwise improvements obey the zero-test bound. -/
theorem disj_witness_bound_under_pruning (hn : 300000 * (d+3)^2 ≤ n)
    (A : R → Fin (2^c) → Word n → Prop) (B : R → Fin (2^c) → Word n → Prop)
    (hc : ∀ x y, disj n x y → 2/3 ≤ prob (fun r => ∃ i, A r i x ∧ B r i y))
    (hs : ∀ x y, ¬ disj n x y → prob (fun r => ∃ i, A r i x ∧ B r i y) ≤ 1/3) :
    1/4 ≤ prob (fun r => ∀ C D, Improves (disj n) (A r) (B r) C D →
      HardFamily d (ambiguous (disj n) C D)) :=
  prob_improvements A B hc hs _ (disj_witness_bound hn)

/-- Every improving decomposition on at least one quarter of tapes has
both many distinct ambiguous witness sets and many distinct multiplicities. -/
theorem disj_witness_patterns_under_pruning
    (A : R → Fin (2^c) → Word n → Prop) (B : R → Fin (2^c) → Word n → Prop)
    (hc : ∀ x y, disj n x y → 2/3 ≤ prob (fun r => ∃ i, A r i x ∧ B r i y))
    (hs : ∀ x y, ¬ disj n x y → prob (fun r => ∃ i, A r i x ∧ B r i y) ≤ 1/3) :
    1/4 ≤ prob (fun r => ∀ C D, Improves (disj n) (A r) (B r) C D →
      let F := ambiguous (disj n) C D
      Nat.sqrt (n / 300000) ≤ c + 16 * (Nat.clog 2 (F.card+1)+1) * (Nat.clog 2 (n+1)+2) + 9 ∧
      Nat.sqrt (n / 300000) ≤ c + 2 * ((c+1) * (multiplicities F).card) + 9) :=
  prob_improvements A B hc hs _ disj_witness_patterns

end Cslib.Communication.Hierarchy.AM
