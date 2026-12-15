/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lifting.Lines.HostInputs

/-!
# Deleting one butterfly route

Each changed bit has a source at a tail of the deleted route and a destination
at a head of that route. This includes loops newly placed on vacated sites.
Two states with all surviving routes equal give the same intermediate input.
-/
public section

namespace Cslib.Communication.Lifting.Lines.Host

variable {n : ℕ}


open scoped Classical

@[expose] def rest (i j : Word n) : Prop := active j ∧ j ≠ i

@[expose] noncomputable def omitRoute (x : State n) (i : Word n) : Edge n → Bool :=
  bits x (rest i)

private theorem used_keep {x : State n} {i : Word n} {v : Vertex n}
    (h : Used x (rest i) v) : Used x active v := by
  obtain ⟨j, hj, t, rfl⟩ := h
  exact ⟨j, hj.1, t, rfl⟩

private theorem change {x : State n} {i : Word n} {e : Edge n}
    (h : bits x active e ≠ omitRoute x i e) :
    active i ∧ (∃ t, tail x i t = src e) ∧ (∃ t, head x i t = dst e) := by
  by_cases ho : Chosen x active e
  · have hn : ¬ Chosen x (rest i) e := by
      intro ht
      exact h (((chosen_iff x active e).mpr ho).trans ((chosen_iff x _ e).mpr ht).symm)
    rcases ho with ⟨j, hj, t, rfl⟩ | ⟨hl, hm, hu⟩
    · by_cases he : j = i
      · subst j
        exact ⟨hj, ⟨t, rfl⟩, ⟨t, rfl⟩⟩
      · exact (hn (.inl ⟨j, ⟨hj, he⟩, t, rfl⟩)).elim
    · exact (hn (.inr ⟨hl, hm, fun hh => hu (used_keep hh)⟩)).elim
  · have hy : Chosen x (rest i) e := by
      by_contra hn
      exact h (by simp [omitRoute, bits, ho, hn])
    rcases hy with ⟨j, hj, t, rfl⟩ | ⟨hl, hm, hu⟩
    · exact (ho (.inl ⟨j, hj.1, t, rfl⟩)).elim
    have he : Used x active (src e) := by
      by_contra hn
      exact ho (.inr ⟨hl, hm, hn⟩)
    obtain ⟨j, hj, t, ht⟩ := he
    have eji : j = i := by
      by_contra hn
      exact hu ⟨j, ⟨hj, hn⟩, t, ht⟩
    subst j
    exact ⟨hj, ⟨t.succ, (tail_site x i t).trans ht⟩,
      ⟨t.castSucc, (head_site x i t).trans (ht.trans hl)⟩⟩

theorem independent {x : State n} (hx : Safe x) {i j : Word n} (hij : i ≠ j)
    (e e' : Edge n) (h : bits x active e ≠ omitRoute x i e)
    (h' : bits x active e' ≠ omitRoute x j e') :
    src e ≠ src e' ∧ dst e ≠ dst e' := by
  obtain ⟨hi, ⟨u, hu⟩, ⟨v, hv⟩⟩ := change h
  obtain ⟨hj, ⟨u', hu'⟩, ⟨v', hv'⟩⟩ := change h'
  constructor
  · intro hsrc
    exact hij (tail_unique hx hi hj (hu.trans (hsrc.trans hu'.symm))).1
  · intro hdst
    exact hij (head_unique hx hi hj (hv.trans (hdst.trans hv'.symm))).1

theorem omitRoute_eq {x y : State n} {i : Word n}
    (h : ∀ j, j ≠ zero n → j ≠ i → x.perm j = y.perm j ∧ x.color j = y.color j) :
    omitRoute x i = omitRoute y i := by
  have hsite (j : Word n) (hj : rest i j) (t : Fin n) : site x j t = site y j t := by
    obtain ⟨hp, hc⟩ := h j hj.1 hj.2
    simp [site, hp, hc]
  have hedge (j : Word n) (hj : rest i j) (t : Fin (n+1)) :
      pathEdge x j t = pathEdge y j t := by
    apply ext
    · change tail x j t = tail y j t
      unfold tail
      split
      · rw [(h j hj.1 hj.2).1]
      · exact hsite _ hj _
    · change head x j t = head y j t
      unfold head
      split
      · exact hsite _ hj _
      · rfl
  have hu (v : Vertex n) : Used x (rest i) v ↔ Used y (rest i) v := by
    unfold Used
    refine exists_congr fun j => and_congr_right fun hj => ?_
    simp only [hsite j hj]
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [omitRoute, omitRoute, chosen_iff, chosen_iff, Chosen, Chosen, hu]
  refine or_congr_left' (fun _ => exists_congr fun j => and_congr_right fun hj => ?_)
  simp only [hedge j hj]

end Cslib.Communication.Lifting.Lines.Host
