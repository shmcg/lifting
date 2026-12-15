/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lifting.Lines.HostGraph

/-!
# Vertex-disjoint routes for a safe state

Steps are numbered 0 through n. The first leaves an external vertex and the
last enters one. At each end of an edge, the layer determines the step and the
address plus lane determine the path.
-/
public section

namespace Cslib.Communication.Lifting.Lines.Host

variable {n : ℕ}


@[expose] def site (x : State n) (i : Word n) (t : Fin n) : Vertex n :=
  (some (t, x.color i t), weave t.val i (x.perm i))

@[expose] def tail (x : State n) (i : Word n) (t : Fin (n + 1)) : Vertex n :=
  if h : t.val = 0 then (none, x.perm i)
  else site x i ⟨t.val - 1, by omega⟩

@[expose] def head (x : State n) (i : Word n) (t : Fin (n + 1)) : Vertex n :=
  if h : t.val < n then site x i ⟨t.val, h⟩
  else (none, i)

theorem before_tail (x : State n) (i : Word n) (t : Fin (n + 1)) :
    before (tail x i t) = t.val := by
  unfold tail
  split
  · simp [before, *]
  · simp only [site, before]; omega

theorem after_head (x : State n) (i : Word n) (t : Fin (n + 1)) :
    after (head x i t) = t.val := by
  unfold head
  split
  · rfl
  · simp only [after]; omega

theorem edge_arc (x : State n) (i : Word n) (t : Fin (n + 1)) :
    arc (tail x i t) (head x i t) := by
  refine .inr ⟨(before_tail x i t).trans (after_head x i t).symm, ?_⟩
  intro k hk
  rw [before_tail] at hk
  unfold tail head
  split <;> split <;> simp only [site, weave] <;> (try split_ifs) <;> first | rfl | omega

theorem site_unique {x : State n} (hx : Safe x) {i j : Word n}
    (hi : i ≠ zero n) (hj : j ≠ zero n) {t t' : Fin n}
    (h : site x i t = site x j t') : i = j := by
  simp only [site, Prod.mk.injEq, Option.some.injEq] at h
  obtain rfl := h.1.1
  exact hx i j hi hj t (Prod.ext h.2 h.1.2)

theorem tail_unique {x : State n} (hx : Safe x) {i j : Word n}
    (hi : i ≠ zero n) (hj : j ≠ zero n) {t t' : Fin (n + 1)}
    (h : tail x i t = tail x j t') : i = j ∧ t = t' := by
  have hh := congrArg before h
  rw [before_tail, before_tail] at hh
  obtain rfl := Fin.ext hh
  refine ⟨?_, rfl⟩
  unfold tail at h
  split at h
  · exact x.perm.injective (congrArg Prod.snd h)
  · exact site_unique hx hi hj h

theorem head_unique {x : State n} (hx : Safe x) {i j : Word n}
    (hi : i ≠ zero n) (hj : j ≠ zero n) {t t' : Fin (n + 1)}
    (h : head x i t = head x j t') : i = j ∧ t = t' := by
  have hh := congrArg after h
  rw [after_head, after_head] at hh
  obtain rfl := Fin.ext hh
  refine ⟨?_, rfl⟩
  unfold head at h
  split at h
  · exact site_unique hx hi hj h
  · exact congrArg Prod.snd h

theorem tail_site (x : State n) (i : Word n) (t : Fin n) :
    tail x i t.succ = site x i t := by
  simp [tail]

theorem head_site (x : State n) (i : Word n) (t : Fin n) :
    head x i t.castSucc = site x i t := by
  simp [head]

theorem tail_zero (x : State n) (i : Word n) :
    tail x i 0 = (none, x.perm i) := by simp [tail]

theorem head_last (x : State n) (i : Word n) :
    head x i (Fin.last n) = (none, i) := by simp [head]

theorem tail_external (x : State n) (i : Word n) (t : Fin (n + 1)) (j : Word n)
    (h : tail x i t = (none, j)) : x.perm i = j := by
  unfold tail at h
  split at h
  · exact congrArg Prod.snd h
  · simp [site] at h

theorem head_external (x : State n) (i : Word n) (t : Fin (n + 1)) (j : Word n)
    (h : head x i t = (none, j)) : i = j := by
  unfold head at h
  split at h
  · simp [site] at h
  · exact congrArg Prod.snd h

end Cslib.Communication.Lifting.Lines.Host
