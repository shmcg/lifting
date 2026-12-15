/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lifting.Lines.Host
public import Lifting.Lines.HostSize
public import Lifting.Lines.EOLRank
public import Lifting.Lines.Transfer

/-!
# End of Line with bounded in-degree and out-degree

We replace each vertex of the butterfly by a pair of port chains. A selector
on the new host induces a function on the original host which is correct
at every critical partial matching. This suffices for the counting argument.
-/

@[expose] public section

namespace Cslib.Communication.Lifting.Lines.Host
open Cslib.Logic.PL.StabbingPlanes

variable {n : ℕ}

-- Sharing the two factors keeps instance search small on this iterated sum and product.
scoped instance decNode : DecidableEq (TotalNode n) := instDecidableEqSum

noncomputable def tailVertex : TotalWire n → TotalNode n := Split.endpoint true src outPort
noncomputable def headVertex : TotalWire n → TotalNode n := Split.endpoint false dst inPort
def rootVertex : TotalNode n := .inl start

/-- End of Line on the split host, with one bit per wire. -/
def problem (z : TotalWire n → Bool) (v : TotalNode n) : Prop :=
  eol tailVertex headVertex rootVertex z v

theorem total (z : TotalWire n → Bool) : ∃ v, problem z v :=
  eol_total tailVertex headVertex rootVertex z

theorem bounded_degree (v : TotalNode n) :
    eolDeg tailVertex (fun _ => true) v ≤ 3 ∧ eolDeg headVertex (fun _ => true) v ≤ 3 :=
  ⟨Split.degree true src outPort outPort_inj v, Split.degree false dst inPort inPort_inj v⟩

noncomputable def encode (z : Edge n → Bool) : TotalWire n → Bool :=
  Split.route src dst outPort inPort z

private theorem forced (z : Edge n → Bool) (a : Vertex n)
    (hs : ∀ v, eolDeg src z v ≤ 1) (ht : ∀ v, eolDeg dst z v ≤ 1)
    (ha : ∀ v, eol src dst start z v ↔ v = a) (v : TotalNode n) :
    problem (encode z) v ↔ v = .inl a := by
  rw [problem, encode, tailVertex, headVertex, rootVertex,
    Split.correct src dst outPort inPort start z hs ht]
  simp only [ha, exists_eq_right]

/-- The port chains preserve the disjoint changes found on the butterfly. -/
theorem cbs (hn : 0 < n) : CbsAtLeast (@problem n) ((2^n + 7) / 8) := by
  intro f hf
  let decode : TotalNode n → Vertex n := Sum.elim id (fun _ => start)
  let g (z : Edge n → Bool) := decode (f (encode z))
  have hg : ∀ z a, (∀ v, eolDeg src z v ≤ 1) → (∀ v, eolDeg dst z v ≤ 1) →
      (∀ v, eol src dst start z v ↔ v = a) → g z = a := by
    intro z a hs ht ha
    exact congrArg decode ((forced z a hs ht ha _).mp (hf _))
  obtain ⟨z, a, d, y, ha, hs, ht, hsize, hc, hsep⟩ := witness hn g hg
  refine cbs_of_finset _ f (encode z) (fun i => encode (y i)) d ?_ ?_ ?_ ?_
  · intro v
    rw [forced z a hs ht ha, (forced z a hs ht ha _).mp (hf _)]
  · exact fun i hi he => hc i hi (congrArg decode he)
  · intro i hi j hj hij
    have sep := hsep i hi j hj hij
    exact Split.disjoint src dst outPort inPort z (y i) (y j)
      (fun e e' u v => (sep e e' u v).1) (fun e e' u v => (sep e e' u v).2)
  · have hw : Fintype.card (Word n) = 2^n := by simp [Word]
    rw [hw] at hsize
    omega

/-- The real depth is linear in the number of butterfly addresses. -/
theorem address_lower (hn : 0 < n)
    (p : RealProtocol (TotalWire n → Fin 16) (TotalWire n → BalancedTable (Fin 16)) (TotalNode n))
    (hp : ∀ x y, problem (fun i => decide (x i ∈ (y i).val)) (p.run x y)) :
    2^n ≤ 8 * (288 * 50672) * p.depth := by
  have h := real_of_cbs (cbs hn) p hp
  omega

/-- On the bounded-degree host with N vertices, real depth is Ω(N / (1 + log N)³). -/
theorem real_lower (hn : 0 < n)
    (p : RealProtocol (TotalWire n → Fin 16) (TotalWire n → BalancedTable (Fin 16)) (TotalNode n))
    (hp : ∀ x y, problem (fun i => decide (x i ∈ (y i).val)) (p.run x y)) :
    Fintype.card (TotalNode n) ≤ 500 * (Nat.log 2 (Fintype.card (TotalNode n)) + 1)^3 *
      (8 * (288 * 50672) * p.depth) :=
  (near_linear n).trans (Nat.mul_le_mul_left _ (address_lower hn p hp))

variable (F : Type*) [Field F]

/-- A degree-d multilinear partition of unity supported on valid answers. -/
def HasPartition (n d : ℕ) : Prop :=
  ∃ c : TotalNode n → Finset (TotalWire n) → F,
    (∀ v S, d < S.card → c v S = 0) ∧
    (∀ z v, ¬ problem z v → evalMultilinear (c v) z = 0) ∧
    ∀ z, (∑ v, evalMultilinear (c v) z) = 1

/-- The same hosts have algebraic degree exactly one over every field. -/
theorem degree_one (hn : 0 < n) : HasPartition F n 1 ∧ ¬ HasPartition F n 0 := by
  refine ⟨eol_degree_le_one F (@tailVertex n) headVertex rootVertex,
    eol_no_degree_zero F (@tailVertex n) headVertex rootVertex ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨m, z, y, hk, _, hc, _⟩ := cbs hn (fun _ => v) hv
  have h : 0 < (2 : ℕ)^n := Nat.pow_pos (by decide)
  exact hc ⟨0, by omega⟩ rfl

/-- A supported algebraic tiling of the balanced lift with total rank at
most one plus 32 times the number of wires. See also `size_wires`. -/
theorem rank_sum_le (n : ℕ) :
    ∃ M : TotalNode n → Matrix (TotalWire n → Fin 16) (TotalWire n → BalancedTable (Fin 16)) F,
      (∀ v x y, M v x y ≠ 0 → problem (fun e => decide (x e ∈ (y e).val)) v) ∧
      (∑ v, M v) = Matrix.of (fun _ _ => (1 : F)) ∧
      (∑ v, (M v).rank) ≤ 1 + 32 * Fintype.card (TotalWire n) :=
  eol_rank_sum_le F (@tailVertex n) headVertex rootVertex

end Cslib.Communication.Lifting.Lines.Host
