module

public import Lifting.Triangle.JointDepth
public import CslibFrontier.Computability.Communication.Protocol
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Sharing protocol blocks

Fix each bit protocol on the full product. A jump transcript of that
protocol determines a rectangle independently of the history of earlier
blocks. The compiler creates one state per jump transcript, plus the root.
A state runs its destination's protocol restricted to the state's rectangle.
At a jump we can forget that restriction because the whole transcript
rectangle lies in the destination's domain.
-/

namespace TriangleLift
open Finset Cslib.Communication
open scoped Classical

variable {X Y Z A : Type} {R : X → Y → Z → Prop}

/-- Transcript rectangles and the binary covers inside a bit tree.
The terminal boxes remember the output and the complete rectangle on
which the protocol produces this output. -/
private structure Layout (p : Protocol X Y A) (b : Box X Y)
    (S : Finset (RankedBox X Y)) (T : Finset (Box X Y × A)) : Prop where
  top : (b, p.depth) ∈ S
  size : S.card + 1 ≤ 2 * p.leafCount
  leaves : T.card ≤ p.leafCount
  shape : ∀ v ∈ S, LowerCover S v ∨ ∃ z, (v.1, z) ∈ T
  valid : ∀ t ∈ T, ∀ x y, Inside t.1 x y → Inside b x y ∧ p.run x y = t.2

private theorem Layout.join {p q : Protocol X Y A} {b a c : Box X Y}
    {S S' : Finset (RankedBox X Y)} {T T' : Finset (Box X Y × A)}
    (l : Layout p a S T) (r : Layout q c S' T') (t : Protocol X Y A)
    (depth : t.depth = max p.depth q.depth + 1)
    (leaves : t.leafCount = p.leafCount + q.leafCount)
    (cover : ∀ x y, Inside b x y → Inside a x y ∨ Inside c x y)
    (left : ∀ x y, Inside a x y → Inside b x y ∧ t.run x y = p.run x y)
    (right : ∀ x y, Inside c x y → Inside b x y ∧ t.run x y = q.run x y) :
    ∃ W U, Layout t b W U := by
  let root := (b, t.depth)
  let W := insert root (S ∪ S')
  have sub : S ⊆ W := fun _ h => mem_insert_of_mem (mem_union_left _ h)
  have sub' : S' ⊆ W := fun _ h => mem_insert_of_mem (mem_union_right _ h)
  refine ⟨W, T ∪ T', mem_insert_self _ _, ?_, ?_, ?_, ?_⟩
  · have h : W.card ≤ S.card + S'.card + 1 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ (card_union_le _ _))
    rw [leaves]
    have := l.size
    have := r.size
    omega
  · rw [leaves]
    exact (card_union_le _ _).trans (Nat.add_le_add l.leaves r.leaves)
  · intro v hv
    rcases mem_insert.mp hv with eq | h
    · subst v
      refine .inl ⟨_, sub l.top, _, sub' r.top, ?_, ?_, cover⟩
      · change p.depth < t.depth
        omega
      · change q.depth < t.depth
        omega
    rcases mem_union.mp h with h | h
    · rcases l.shape _ h with ⟨u, hu, w, hw, hc⟩ | ⟨z, hz⟩
      · exact .inl ⟨u, sub hu, w, sub hw, hc⟩
      · exact .inr ⟨z, mem_union_left _ hz⟩
    · rcases r.shape _ h with ⟨u, hu, w, hw, hc⟩ | ⟨z, hz⟩
      · exact .inl ⟨u, sub' hu, w, sub' hw, hc⟩
      · exact .inr ⟨z, mem_union_right _ hz⟩
  · intro u hu x y hxy
    rcases mem_union.mp hu with h | h
    · obtain ⟨ha, he⟩ := l.valid u h x y hxy
      obtain ⟨hb, he'⟩ := left x y ha
      exact ⟨hb, he'.trans he⟩
    · obtain ⟨hc, he⟩ := r.valid u h x y hxy
      obtain ⟨hb, he'⟩ := right x y hc
      exact ⟨hb, he'.trans he⟩

private theorem protocolLayout (p : Protocol X Y A) (b : Box X Y) :
    ∃ S T, Layout p b S T := by
  induction p generalizing b with
  | output z =>
    refine ⟨{(b, 0)}, {(b, z)}, by simp, by simp, by simp, ?_, ?_⟩
    · intro v hv
      obtain rfl := mem_singleton.mp hv
      exact .inr ⟨z, mem_singleton_self _⟩
    · intro t ht x y hxy
      obtain rfl := mem_singleton.mp ht
      exact ⟨hxy, rfl⟩
  | alice f p q ih ih' =>
    obtain ⟨_, _, l⟩ := ih ({x | x ∈ b.1 ∧ f x = false}, b.2)
    obtain ⟨_, _, r⟩ := ih' ({x | x ∈ b.1 ∧ f x = true}, b.2)
    refine l.join r _ rfl rfl ?_ ?_ ?_
    · intro x y h
      cases e : f x
      · exact .inl ⟨⟨h.1, e⟩, h.2⟩
      · exact .inr ⟨⟨h.1, e⟩, h.2⟩
    · intro x y h
      exact ⟨⟨h.1.1, h.2⟩, by simp [h.1.2]⟩
    · intro x y h
      exact ⟨⟨h.1.1, h.2⟩, by simp [h.1.2]⟩
  | bob g p q ih ih' =>
    obtain ⟨_, _, l⟩ := ih (b.1, {y | y ∈ b.2 ∧ g y = false})
    obtain ⟨_, _, r⟩ := ih' (b.1, {y | y ∈ b.2 ∧ g y = true})
    refine l.join r _ rfl rfl ?_ ?_ ?_
    · intro x y h
      cases e : g y
      · exact .inl ⟨h.1, h.2, e⟩
      · exact .inr ⟨h.1, h.2, e⟩
    · intro x y h
      exact ⟨⟨h.1, h.2.1⟩, by simp [h.2.2]⟩
    · intro x y h
      exact ⟨⟨h.1, h.2.1⟩, by simp [h.2.2]⟩

private theorem Layout.bound {p : Protocol X Y A} {b : Box X Y}
    {S : Finset (RankedBox X Y)} {T : Finset (Box X Y × A)}
    (l : Layout p b S T) {d : ℕ} (h : p.depth ≤ d) :
    S.card ≤ 2 ^ (d + 1) := by
  rw [pow_succ']
  exact (Nat.le_succ _).trans (l.size.trans (Nat.mul_le_mul_left _
    (p.leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right (by decide) h))))

/-- A bit protocol is already a rectangle tree. -/
theorem JointRect.ofProtocol (p : Protocol X Y Z) (correct : ∀ x y, R x y (p.run x y)) :
    JointRect R (2 ^ (p.depth + 1)) p.depth := by
  obtain ⟨S, T, l⟩ := protocolLayout p (Set.univ, Set.univ)
  refine ⟨S, l.bound le_rfl, ⟨_, le_rfl, l.top⟩, ?_⟩
  intro v hv
  rcases l.shape v hv with h | ⟨z, hz⟩
  · exact .inr h
  · refine .inl ⟨z, ?_⟩
    intro x y h
    have e : p.run x y = z := (l.valid _ hz x y h).2
    rw [← e]
    exact correct x y

/-- Restrict a protocol node to the input state while adding the part
of its height reserved for later blocks. -/
private def inBlock (a : Box X Y) (h : ℕ) (v : RankedBox X Y) : RankedBox X Y :=
  ((a.1 ∩ v.1.1, a.2 ∩ v.1.2), h + v.2)

private theorem inside_block {a : Box X Y} {h : ℕ} {v : RankedBox X Y} {x : X} {y : Y} :
    Inside (inBlock a h v).1 x y ↔ Inside a x y ∧ Inside v.1 x y :=
  ⟨fun p => ⟨⟨p.1.1, p.2.1⟩, p.1.2, p.2.2⟩, fun p => ⟨⟨p.1.1, p.2.1⟩, p.1.2, p.2.2⟩⟩

private theorem LowerCover.inBlock {S W : Finset (RankedBox X Y)} {v : RankedBox X Y}
    (cover : LowerCover S v) (a : Box X Y) (h : ℕ)
    (mem : ∀ u ∈ S, inBlock a h u ∈ W) :
    LowerCover W (inBlock a h v) := by
  obtain ⟨b, hb, c, hc, lb, lc, cov⟩ := cover
  refine ⟨_, mem b hb, _, mem c hc, Nat.add_lt_add_left lb _, Nat.add_lt_add_left lc _, ?_⟩
  intro x y hxy
  obtain ⟨ha, hv⟩ := inside_block.mp hxy
  rcases cov x y hv with hx | hx
  · exact .inl (inside_block.mpr ⟨ha, hx⟩)
  · exact .inr (inside_block.mpr ⟨ha, hx⟩)

private theorem jump_decreases {d k a b : ℕ} (hk : 1 ≤ k) (le : b + k ≤ a) :
    (d + 1) * (b / k) + d < (d + 1) * (a / k) := by
  have h : (b + k) / k ≤ a / k := Nat.div_le_div_right le
  rw [Nat.add_div_right _ hk] at h
  have m := Nat.mul_le_mul_left (d + 1) h
  rw [Nat.mul_succ] at m
  omega

/-- A local protocol can fail only outside its domain. A jump must be sound
on the whole transcript rectangle, even outside the starting domain.
There is at most one state per terminal transcript in each protocol.
One extra edge per block allows us to replace the current box by its
larger transcript rectangle before the next simulation. -/
theorem compile_blocks [Nonempty Z] {s k d : ℕ}
    (D : Fin s → X → Y → Prop) (ht : Fin s → ℕ) (root : Fin s)
    (hroot : ∀ x y, D root x y)
    (p : Fin s → Protocol X Y (Option (Z ⊕ Fin s)))
    (hp : ∀ v, (p v).depth ≤ d) (hk : 1 ≤ k)
    (correct : ∀ v x y, match (p v).run x y with
      | none => ¬D v x y
      | some (.inl z) => R x y z
      | some (.inr w) => D w x y ∧ w < v ∧ ht w + k ≤ ht v) :
    JointRect R ((1 + s * 2^d) * 2^(d+1)) ((d+1)*(ht root / k + 1)) := by
  let full : Box X Y := (Set.univ, Set.univ)
  choose S T layout using fun v => protocolLayout (p v) full
  let initial := (root, full)
  let entry (t : Box X Y × Option (Z ⊕ Fin s)) : Fin s × Box X Y :=
    match t.2 with
    | some (.inr w) => (w, t.1)
    | _ => initial
  let states := insert initial (univ.biUnion fun v => (T v).image entry)
  have states_card : states.card ≤ 1 + s * 2^d := by
    rw [Nat.add_comm 1]
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    have bound := card_biUnion_le_card_mul (univ : Finset (Fin s))
      (fun v => (T v).image entry) (2^d) fun v _ =>
        card_image_le.trans ((layout v).leaves.trans
          ((p v).leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right (by decide) (hp v))))
    rwa [card_univ, Fintype.card_fin] at bound
  have allowed (a) (ha : a ∈ states) (x y) (h : Inside a.2 x y) : D a.1 x y := by
    rcases mem_insert.mp ha with rfl | hi
    · exact hroot x y
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp hi
    obtain ⟨⟨b, z⟩, hb, rfl⟩ := mem_image.mp hv
    rcases z with _ | (z | w)
    · exact hroot x y
    · exact hroot x y
    · have e : (p v).run x y = some (.inr w) := ((layout v).valid _ hb x y h).2
      have c := correct v x y
      rw [e] at c
      exact c.1
  let base (v) := (d+1) * (ht v / k)
  let block (a : Fin s × Box X Y) := (S a.1).image (inBlock a.2 (base a.1))
  let W := states.biUnion block
  have includeNode (a) (ha : a ∈ states) (v) (hv : v ∈ S a.1) :
      inBlock a.2 (base a.1) v ∈ W :=
    mem_biUnion.mpr ⟨a, ha, mem_image_of_mem _ hv⟩
  have enter (a) (ha : a ∈ states) : (a.2, base a.1 + (p a.1).depth) ∈ W := by
    simpa [inBlock, full] using includeNode a ha _ (layout a.1).top
  refine ⟨W, ?_, ⟨_, ?_, enter initial (mem_insert_self _ _)⟩, ?_⟩
  · have bound := card_biUnion_le_card_mul states block (2^(d+1)) fun a _ =>
      card_image_le.trans ((layout a.1).bound (hp a.1))
    exact bound.trans (Nat.mul_le_mul_right _ states_card)
  · change (d+1) * (ht root / k) + (p root).depth ≤ _
    rw [Nat.mul_succ]
    exact Nat.add_le_add_left ((hp root).trans (Nat.le_succ _)) _
  intro t hmem
  obtain ⟨a, ha, hblock⟩ := mem_biUnion.mp hmem
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hblock
  rcases (layout a.1).shape v hv with cover | ⟨z, hz⟩
  · exact .inr (cover.inBlock a.2 (base a.1) (includeNode a ha))
  by_cases hn : ∃ x y, Inside (inBlock a.2 (base a.1) v).1 x y
  case neg =>
    exact .inl ⟨Classical.arbitrary Z, fun x y h => (hn ⟨x, y, h⟩).elim⟩
  obtain ⟨x, y, hxy⟩ := hn
  obtain ⟨hA, hV⟩ := inside_block.mp hxy
  have e : (p a.1).run x y = z := ((layout a.1).valid _ hz x y hV).2
  have c := correct a.1 x y
  rw [e] at c
  rcases z with _ | (z | w)
  · exact (c (allowed a ha x y hA)).elim
  · refine .inl ⟨z, ?_⟩
    intro x' y' h'
    have e' : (p a.1).run x' y' = some (.inl z) :=
      ((layout a.1).valid _ hz x' y' (inside_block.mp h').2).2
    have c' := correct a.1 x' y'
    rw [e'] at c'
    exact c'
  · have hw : (w, v.1) ∈ states := by
      apply mem_insert_of_mem
      exact mem_biUnion.mpr ⟨a.1, mem_univ _, mem_image.mpr ⟨_, hz, rfl⟩⟩
    have lower : base w + (p w).depth < base a.1 + v.2 :=
      (Nat.add_le_add_left (hp w) _).trans_lt
        ((jump_decreases hk c.2.2).trans_le (Nat.le_add_right _ _))
    exact .inr ⟨_, enter _ hw, _, enter _ hw, lower, lower,
      fun _ _ h => .inl (inside_block.mp h).2⟩

end TriangleLift
