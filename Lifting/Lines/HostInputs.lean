/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lifting.Lines.HostRoutes

/-!
# End of Line inputs routed through the butterfly

Switching on a set of paths also selects self-loops at every unused internal
vertex. Turning off one path changes no bits outside its edges and those loops.
-/
public section

namespace Cslib.Communication.Lifting.Lines.Host

variable {n : ℕ}


open scoped Classical

@[expose] def pathEdge (x : State n) (i : Word n) (t : Fin (n + 1)) : Edge n :=
  ⟨(tail x i t, head x i t), edge_arc x i t⟩

@[expose] def loopEdge (v : Vertex n) : Edge n := ⟨(v, v), .inl rfl⟩

@[expose] def Used (x : State n) (I : Word n → Prop) (v : Vertex n) : Prop :=
  ∃ i, I i ∧ ∃ t, site x i t = v

@[expose] def Chosen (x : State n) (I : Word n → Prop) (e : Edge n) : Prop :=
  (∃ i, I i ∧ ∃ t, pathEdge x i t = e) ∨
  (src e = dst e ∧ (src e).1 ≠ none ∧ ¬ Used x I (src e))

@[expose] noncomputable def bits (x : State n) (I : Word n → Prop) (e : Edge n) : Bool :=
  decide (Chosen x I e)

@[expose] def active (i : Word n) : Prop := i ≠ zero n

theorem chosen_iff (x : State n) (I : Word n → Prop) (e : Edge n) :
    bits x I e = true ↔ Chosen x I e := by simp [bits]

theorem tail_used {x : State n} {I : Word n → Prop} {i : Word n} (hi : I i)
    {t : Fin (n+1)} (h : (tail x i t).1 ≠ none) : Used x I (tail x i t) := by
  unfold tail at *
  split at h
  · contradiction
  next ht =>
    rw [dite_eq_right ht]
    exact ⟨i, hi, _, rfl⟩

theorem head_used {x : State n} {I : Word n → Prop} {i : Word n} (hi : I i)
    {t : Fin (n+1)} (h : (head x i t).1 ≠ none) : Used x I (head x i t) := by
  unfold head at *
  split at h
  next ht =>
    rw [dite_eq_left ht]
    exact ⟨i, hi, _, rfl⟩
  · contradiction

theorem src_unique {x : State n} (hx : Safe x) {e e' : Edge n}
    (h : Chosen x active e) (h' : Chosen x active e') (he : src e = src e') :
    e = e' := by
  rcases h with ⟨i, hi, t, rfl⟩ | ⟨ho, hm, hu⟩ <;>
    rcases h' with ⟨j, hj, t', rfl⟩ | ⟨ho', hm', hu'⟩
  · obtain ⟨rfl, rfl⟩ := tail_unique hx hi hj he
    rfl
  · rw [← he] at hm' hu'
    exact (hu' (tail_used hi hm')).elim
  · rw [he] at hm hu
    exact (hu (tail_used hj hm)).elim
  · exact ext e e' he (ho.symm.trans (he.trans ho'))

theorem dst_unique {x : State n} (hx : Safe x) {e e' : Edge n}
    (h : Chosen x active e) (h' : Chosen x active e') (he : dst e = dst e') :
    e = e' := by
  rcases h with ⟨i, hi, t, rfl⟩ | ⟨ho, hm, hu⟩ <;>
    rcases h' with ⟨j, hj, t', rfl⟩ | ⟨ho', hm', hu'⟩
  · obtain ⟨rfl, rfl⟩ := head_unique hx hi hj he
    rfl
  · rw [ho', ← he] at hm' hu'
    exact (hu' (head_used hi hm')).elim
  · rw [ho, he] at hm hu
    exact (hu (head_used hj hm)).elim
  · exact ext e e' (ho.trans (he.trans ho'.symm)) he

theorem has_out {x : State n} (v : Vertex n) :
    (∃ e, Chosen x active e ∧ src e = v) ↔ v ≠ (none, x.perm (zero n)) := by
  constructor
  · rintro ⟨e,h,rfl⟩ hv
    rcases h with ⟨i, hi, t, rfl⟩ | ⟨_, hm, _⟩
    · exact hi (x.perm.injective (tail_external x i t _ hv))
    · exact hm (congrArg Prod.fst hv)
  · intro hv
    by_cases hu : Used x active v
    · obtain ⟨i, hi, t, rfl⟩ := hu
      exact ⟨pathEdge x i t.succ, .inl ⟨i, hi, _, rfl⟩, tail_site x i t⟩
    rcases v with ⟨_ | c, w⟩
    · have hi : active (x.perm.symm w) := by
        intro h
        have he : w = x.perm (zero n) := by rw [← h, Equiv.apply_symm_apply]
        exact hv (Prod.ext rfl he)
      refine ⟨pathEdge x (x.perm.symm w) 0, .inl ⟨_, hi, _, rfl⟩, ?_⟩
      exact (tail_zero _ _).trans (Prod.ext rfl (x.perm.apply_symm_apply w))
    · exact ⟨loopEdge (some c, w), .inr ⟨rfl, by simp [loopEdge, src], hu⟩, rfl⟩

theorem has_in {x : State n} (v : Vertex n) :
    (∃ e, Chosen x active e ∧ dst e = v) ↔ v ≠ start := by
  constructor
  · rintro ⟨e,h,rfl⟩ hv
    rcases h with ⟨i, hi, t, rfl⟩ | ⟨hl, hm, _⟩
    · exact hi (head_external x i t _ hv)
    · exact hm (congrArg Prod.fst (hl.trans hv))
  · intro hv
    by_cases hu : Used x active v
    · obtain ⟨i, hi, t, rfl⟩ := hu
      exact ⟨pathEdge x i t.castSucc, .inl ⟨i, hi, _, rfl⟩, head_site x i t⟩
    rcases v with ⟨_ | c, w⟩
    · have hi : active w := fun h => hv (Prod.ext rfl h)
      exact ⟨pathEdge x w (Fin.last n), .inl ⟨_, hi, _, rfl⟩, head_last x w⟩
    · exact ⟨loopEdge (some c, w), .inr ⟨rfl, by simp [loopEdge, src], hu⟩, rfl⟩

private theorem deg_of_unique {x : State n} (f : Edge n → Vertex n) (hole : Vertex n)
    (hu : ∀ {e e'}, Chosen x active e → Chosen x active e' → f e = f e' → e = e')
    (hh : ∀ v, (∃ e, Chosen x active e ∧ f e = v) ↔ v ≠ hole) (v : Vertex n) :
    eolDeg f (bits x active) v = if v = hole then 0 else 1 := by
  simp only [eolDeg, chosen_iff]
  split
  next h =>
    apply Finset.card_eq_zero.mpr
    exact Finset.filter_eq_empty_iff.mpr fun e _ he => (hh v).mp ⟨e, he⟩ h
  next h =>
    obtain ⟨e, he, hve⟩ := (hh v).mpr h
    apply Finset.card_eq_one.mpr
    refine ⟨e, ?_⟩
    ext e'
    rw [Finset.mem_filter, Finset.mem_singleton, and_iff_right (Finset.mem_univ e')]
    exact ⟨fun h' => hu h'.1 he (h'.2.trans hve.symm), by rintro rfl; exact ⟨he, hve⟩⟩

theorem degree_out {x : State n} (hx : Safe x) (v : Vertex n) :
    eolDeg src (bits x active) v = if v = (none, x.perm (zero n)) then 0 else 1 :=
  deg_of_unique src _ (src_unique hx) has_out v

theorem degree_in {x : State n} (hx : Safe x) (v : Vertex n) :
    eolDeg dst (bits x active) v = if v = start then 0 else 1 :=
  deg_of_unique dst _ (dst_unique hx) has_in v

theorem critical {x : State n} (hx : Safe x) (v : Vertex n) :
    eol src dst start (bits x active) v ↔ v = (none, x.perm (zero n)) := by
  simp only [eol, degree_in hx, degree_out hx]
  split_ifs <;> simp_all

end Cslib.Communication.Lifting.Lines.Host
