module

public import Lifting.Triangle.JointDepth
public import CslibFrontier.Computability.Communication.Protocol

@[expose] public section

/-!
# Routing a binary rectangle cover

One party alone can always choose a valid child. Unfolding the resulting
choices gives a bit protocol at the same depth as the rectangle DAG.
-/

namespace TriangleLift

open Cslib.Communication
open scoped Classical

variable {X Y Z : Type} {R : X → Y → Z → Prop}

private theorem routeCover {p a b : Box X Y} {d : ℕ}
    (cover : ∀ x y, Inside p x y → Inside a x y ∨ Inside b x y)
    (l r : Protocol X Y Z) (hl : l.depth ≤ d) (hr : r.depth ≤ d)
    (left : ∀ x y, Inside a x y → R x y (l.run x y))
    (right : ∀ x y, Inside b x y → R x y (r.run x y)) :
    ∃ q : Protocol X Y Z, q.depth ≤ d + 1 ∧ ∀ x y, Inside p x y → R x y (q.run x y) := by
  by_cases rows : ∀ x ∈ p.1, (∀ y ∈ p.2, Inside a x y) ∨ (∀ y ∈ p.2, Inside b x y)
  · let choose (x : X) := decide (∀ y ∈ p.2, Inside a x y)
    refine ⟨.alice choose r l, Nat.succ_le_succ (max_le hr hl), ?_⟩
    intro x y h
    by_cases ha : ∀ y ∈ p.2, Inside a x y
    · rw [Protocol.run_alice, show choose x = true from decide_eq_true ha]
      exact left x y (ha y h.2)
    · simpa [choose, ha] using right x y ((rows x h.1).resolve_left ha y h.2)
  -- A row requiring both children witnesses a column belonging only to
  -- the first. This forces the first child to contain every parent row.
  push Not at rows
  obtain ⟨x, hx, ⟨y, hy, hya⟩, z, hz, hzb⟩ := rows
  have hxB := (cover x y ⟨hx, hy⟩).resolve_left hya
  let choose (v : Y) := decide (v ∈ a.2)
  refine ⟨.bob choose r l, Nat.succ_le_succ (max_le hr hl), ?_⟩
  intro u v h
  by_cases ha : v ∈ a.2
  · have huA := (cover u z ⟨h.1, hz⟩).resolve_right fun e => hzb ⟨hxB.1, e.2⟩
    simpa [choose, ha] using left u v ⟨huA.1, ha⟩
  · have hvB := (cover u v h).resolve_left fun e => ha e.2
    simpa [choose, ha] using right u v hvB

/-- A binary rectangle DAG of depth at most `d` gives a deterministic
protocol with at most `d` bits. No restriction on the size is needed. -/
theorem JointRect.toProtocol {m d : ℕ} (h : JointRect R m d) :
    ∃ p : Protocol X Y Z, p.depth ≤ d ∧ ∀ x y, R x y (p.run x y) := by
  obtain ⟨S, _, ⟨t, ht, root⟩, step⟩ := h
  suffices solve : ∀ n, ∀ v ∈ S, v.2 ≤ n → ∃ p : Protocol X Y Z,
      p.depth ≤ n ∧ ∀ x y, Inside v.1 x y → R x y (p.run x y) by
    obtain ⟨p, hp, valid⟩ := solve d _ root ht
    exact ⟨p, hp, fun x y => valid x y ⟨Set.mem_univ _, Set.mem_univ _⟩⟩
  intro n
  induction n with
  | zero =>
    intro v hv bound
    rcases step v hv with ⟨z, hz⟩ | ⟨a, _, _, _, ha, _⟩
    · exact ⟨.output z, Nat.zero_le _, hz⟩
    · omega
  | succ n ih =>
    intro v hv bound
    rcases step v hv with ⟨z, hz⟩ | ⟨a, ha, b, hb, la, lb, cover⟩
    · exact ⟨.output z, Nat.zero_le _, hz⟩
    obtain ⟨l, hl, left⟩ := ih a ha (by omega)
    obtain ⟨r, hr, right⟩ := ih b hb (by omega)
    exact routeCover cover l r hl hr left right

end TriangleLift
