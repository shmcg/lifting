/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lifting.Lines.HostDelete
public import Lifting.Lines.HostSwap
import Lifting.Lines.Proposal

/-!
# A butterfly host with many sensitive deletions

We adapt the routing approach of Göös and Rubinstein, *Near-Optimal Communication
Lower Bounds for Approximate Nash Equilibria*, §3. A permutation with one missing
route allows cycles. This replaces random embedding estimates by a finite count.

An accepted proposal replaces the path to one destination by a path from the
unmatched source. Deleting that destination's path in either state gives the
same intermediate graph. Since the two critical answers differ, the deletion
changes the selector at one end of the pair. At least a quarter of all proposals
are accepted and exchanges are involutive. Hence some critical input admits
at least 2^n / 8 sensitive deletions. Their disjointness holds separately on
outgoing and incoming stars, which permits a degree reduction.
-/
public section

namespace Cslib.Communication.Lifting.Lines.Host

variable {n : ℕ}

open Finset
open scoped Classical

/-- The selector need only be correct on critical partial matchings. -/
theorem witness (hn : 0 < n) (f : (Edge n → Bool) → Vertex n)
    (hf : ∀ z a, (∀ v, eolDeg src z v ≤ 1) → (∀ v, eolDeg dst z v ≤ 1) →
       (∀ v, eol src dst start z v ↔ v = a) → f z = a) :
    ∃ z a, ∃ (d : Finset (Word n)) (y : Word n → Edge n → Bool),
      (∀ v, eol src dst start z v ↔ v = a) ∧
      (∀ v, eolDeg src z v ≤ 1) ∧
      (∀ v, eolDeg dst z v ≤ 1) ∧
      Fintype.card (Word n) ≤ 8 * d.card ∧
      (∀ i ∈ d, f (y i) ≠ f z) ∧
      (∀ i ∈ d, ∀ j ∈ d, i ≠ j → ∀ e e', z e ≠ y i e → z e' ≠ y j e' →
        src e ≠ src e' ∧ dst e ≠ dst e') := by
  have out (x : Good n) (v : Vertex n) : eolDeg src (bits x.val active) v ≤ 1 := by
    rw [degree_out x.property]
    split <;> decide
  have incoming (x : Good n) (v : Vertex n) : eolDeg dst (bits x.val active) v ≤ 1 := by
    rw [degree_in x.property]
    split <;> decide
  have correct (x : Good n) : f (bits x.val active) = (none, x.val.perm (zero n)) :=
    hf _ _ (out x) (incoming x) (critical x.property)
  let moved (x : Good n) (i : Word n) := f (omitRoute x.val i) ≠ f (bits x.val active)
  have hmove (x : Good n) (u : Word n × Paint n) (h : valid x u) :
      moved x u.1 ∨ moved (step (x, u)).1 (step (x, u)).2.1 := by
    obtain ⟨he, hd, _, hr⟩ := spec x u h
    rw [he]
    let y := (step (x, u)).1
    have hm : omitRoute x.val u.1 = omitRoute y.val u.1 := omitRoute_eq hr
    change moved x u.1 ∨ moved y u.1
    unfold moved
    rw [hm, correct x, correct y]
    by_contra! hh
    exact hd (congrArg Prod.snd (hh.1.symm.trans hh.2))
  obtain ⟨x, hx⟩ := proposal valid step (involutive_step n) (mass hn) moved hmove
  refine ⟨bits x.val active, (none, x.val.perm (zero n)), univ.filter (moved x),
    omitRoute x.val, critical x.property, out x, incoming x, hx, ?_, ?_⟩
  · exact fun _ hi => (mem_filter.mp hi).2
  · exact fun _ _ _ _ hij => independent x.property hij

end Cslib.Communication.Lifting.Lines.Host
