/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lifting.Lines.GridVariant
public import Lifting.Index.BalancedCorrelation
public import CslibFrontier.Logics.Propositional.StabbingPlanes.LowerBounds
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Tracing a line by real comparisons

Alice sends the four bits of an address and Bob announces the bit stored
there. Each step checks both ends of the proposed edge, reading four such
bits. This gives an upper bound linear in the number of layers even when
there are disconnected paths and inconsistent pointer fields.
-/

public section

namespace Cslib.Communication.Lifting.Lines

open Cslib.Logic.PL.StabbingPlanes

private theorem send_word {X Y Z : Type*} {d n : ℕ} (f : X → Fin n → Bool)
    (p : (Fin n → Bool) → RealProtocol X Y Z) (hp : ∀ w, (p w).depth ≤ d) :
    ∃ q : RealProtocol X Y Z, q.depth ≤ n + d ∧ ∀ x y, q.run x y = (p (f x)).run x y := by
  induction n with
  | zero =>
    refine ⟨p Fin.elim0, by simpa using hp Fin.elim0, fun x y => ?_⟩
    rw [Subsingleton.elim (f x) Fin.elim0]
  | succ n ih =>
    have select (b : Bool) := ih (fun x => Fin.tail (f x))
      (fun w => p (Fin.cons b w)) (fun _ => hp _)
    obtain ⟨p₀, hd₀, hr₀⟩ := select false
    obtain ⟨p₁, hd₁, hr₁⟩ := select true
    refine ⟨.query (fun x => if f x 0 then 0 else 1) (fun _ => 1) p₁ p₀, ?_, fun x y => ?_⟩
    · rw [RealProtocol.depth]
      omega
    · rw [RealProtocol.run, hr₁, hr₀]
      conv_rhs => rw [← Fin.cons_self_tail (f x)]
      cases f x 0 <;> simp

variable {I Z : Type*}

/-- A real comparison protocol of depth at most `d` for the balanced
sixteen-address lift of a Boolean search relation. -/
@[expose] def Solves16 (d : ℕ) (r : (I → Bool) → Z → Prop) : Prop :=
  ∃ p : RealProtocol (I → Fin 16) (I → BalancedTable (Fin 16)) Z, p.depth ≤ d ∧
    ∀ x y, r (fun i => decide (x i ∈ (y i).val)) (p.run x y)

/-- Read one lifted bit and continue with the protocol for its value. -/
theorem Solves16.read {d : ℕ} {r : (I → Bool) → Z → Prop} (i : I)
    (h : ∀ b : Bool, Solves16 d (fun z a => z i = b → r z a)) :
    Solves16 (5 + d) r := by
  unfold Solves16 at h
  choose p hd hr using h
  let e : (Fin 4 → Bool) ≃ Fin 16 := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    decide)
  let cont (w : Fin 4 → Bool) : RealProtocol (I → Fin 16) (I → BalancedTable (Fin 16)) Z :=
    .query (fun _ => 0) (fun y => if e w ∈ (y i).val then 1 else 0) (p true) (p false)
  have hc (w) : (cont w).depth ≤ 1 + d := by
    rw [show cont w = _ from rfl, RealProtocol.depth]
    exact Nat.add_le_add_left (max_le (hd true) (hd false)) 1
  obtain ⟨q, hq, hrun⟩ := send_word (fun x => e.symm (x i)) cont hc
  refine ⟨q, by omega, fun x y => ?_⟩
  rw [hrun]
  simp only [cont, RealProtocol.run, e.apply_symm_apply]
  by_cases hi : x i ∈ (y i).val
  · rw [ite_eq_left hi, ite_eq_left zero_lt_one]
    exact hr true x y (by simp [hi])
  · rw [ite_eq_right hi, ite_eq_right (lt_irrefl _)]
    exact hr false x y (by simp [hi])

namespace Grid.Variant

variable {L : ℕ}

private theorem report {z : Coord L → Bool} {u v : Vertex L} (prior : Bool)
    (h : (u = v ∧ v = start L) ∨ edge z u v) (hn : ¬ ∃ w, edge z v w) :
    answer prior (edge z) (if prior then u else v) := by
  rcases h with ⟨rfl, rfl⟩ | he
  · simp only [ite_self]
    exact Or.inl ⟨rfl, hn⟩
  · exact Or.inr (Or.inr ⟨u, v, he, hn, rfl⟩)

private theorem trace_pair (prior : Bool) (n : ℕ) (u v : Vertex L)
    (hv : L + 1 ≤ v.1.val + n) :
    Solves16 (20 * n) (fun z a => ((u = v ∧ v = start L) ∨ edge z u v) →
      answer prior (edge z) a) := by
  induction n generalizing u v with
  | zero =>
    refine ⟨.output (if prior then u else v), Nat.zero_le _, fun _ _ h => report prior h ?_⟩
    rintro ⟨_, h'⟩
    exact (show L < v.1.val by omega).not_ge h'.1
  | succ n ih =>
    rw [show 20 * (n+1) = 5 + (5 + (5 + (5 + 20 * n))) by omega]
    apply Solves16.read (v, true, true)
    intro b
    let w := step v b
    apply Solves16.read (v, true, false)
    intro out
    apply Solves16.read (w, false, false)
    intro pre
    apply Solves16.read (w, false, true)
    intro back
    by_cases good : v.1.val ≤ L ∧ out = true ∧ pre = true ∧ back = b ∧
        (v.1.val = L → b = false)
    · have hw : L + 1 ≤ w.1.val + n := by
        change L + 1 ≤ min (v.1.val + 1) (L + 1) + n
        omega
      obtain ⟨q, hq, hr⟩ := ih v w hw
      refine ⟨q, hq, fun x y hback hpre hout hb _ => hr x y (Or.inr ?_)⟩
      exact ⟨good.1, hout.trans good.2.1, by rw [hb],
        hpre.trans good.2.2.1, hback.trans (good.2.2.2.1.trans hb.symm),
        fun h => hb.trans (good.2.2.2.2 h)⟩
    · refine ⟨.output (if prior then u else v), Nat.zero_le _,
        fun x y hback hpre hout hb h => report prior h ?_⟩
      rintro ⟨w', h₁, h₂, h₃, h₄, h₅, h₆⟩
      have huw : w' = w := h₃.trans (congrArg (step v) hb)
      rw [huw] at h₄ h₅
      exact good ⟨h₁, hout.symm.trans h₂, hpre.symm.trans h₄, hback.symm.trans (h₅.trans hb),
        fun he => hb.symm.trans (h₆ he)⟩

/-- Reporting either endpoint of the last edge of the designated path
costs at most twenty real comparisons per transition. -/
theorem narrow_upper (L : ℕ) (prior : Bool) :
    ∃ p : RealProtocol (Coord L → Fin 16) (Coord L → BalancedTable (Fin 16)) (Vertex L),
      p.depth ≤ 20 * (L + 1) ∧
      ∀ x y, answer prior (edge (fun i => decide (x i ∈ (y i).val))) (p.run x y) := by
  obtain ⟨p, hd, h⟩ := trace_pair prior (L + 1) (start L) (start L) (Nat.le_add_left _ _)
  exact ⟨p, hd, fun x y => h x y (Or.inl ⟨rfl, rfl⟩)⟩

end Grid.Variant

namespace Grid

/-- Tracing the designated path in the balanced lift costs at most twenty comparisons
per layer transition, including the test of the reverse pointer. -/
theorem exists_real_protocol (L : ℕ) :
    ∃ p : RealProtocol (Coord L → Fin 16) (Coord L → BalancedTable (Fin 16)) (Vertex L),
      p.depth ≤ 20 * (L + 1) ∧
      ∀ x y, relation (fun i => decide (x i ∈ (y i).val)) (p.run x y) := by
  obtain ⟨p, hd, h⟩ := Variant.narrow_upper L false
  exact ⟨p, hd, fun x y => (Variant.answer_sink _ _).mp (h x y)⟩

end Grid

end Cslib.Communication.Lifting.Lines
